inductive Level where
  | pub | team | priv
deriving Repr, DecidableEq

def Level.rank : Level → Nat
  | .pub => 0
  | .team => 1
  | .priv => 2

def Level.le (a b : Level) : Prop := a.rank ≤ b.rank

theorem Level.le_refl (a : Level) : Level.le a a := Nat.le_refl _

#check Level.le_refl
#check Level.le_refl .team

theorem Level.le_trans {a b c : Level} (h₁ : Level.le a b) (h₂ : Level.le b c) :
    Level.le a c := Nat.le_trans h₁ h₂

#check @Level.le_trans
#check @Nat.le_trans

example (h : Level.le .pub .team ∧ Level.le .team .priv) :
    --Level.le .pub .priv := Level.le_trans h.left h.right
    Level.le .pub .priv := Level.le_trans h.1 h.2

def Level.join (a b : Level) : Level :=
  if b.rank ≤ a.rank then a else b

theorem Level.join_le {a b ℓ : Level} :
        Level.le (Level.join a b) ℓ ↔ Level.le a ℓ ∧ Level.le b ℓ := by
    unfold Level.join Level.le
    by_cases h : b.rank ≤ a.rank <;> simp [h] <;> omega

example : Level.le .priv .pub ∨ Level.le .team .team :=
  Or.inr (Level.le_refl .team)

example :Level.le .pub .priv ∨ Level.le .team .team :=
    Or.inl (Nat.zero_le (Level.rank .priv - Level.rank .pub))

example : ∃ ℓ : Level, Level.le ℓ ℓ :=
  ⟨.priv, Level.le_refl .priv⟩

example : ∃ l : Level, Level.le .pub l :=
    ⟨ .pub, Level.le_refl .pub ⟩

example (a b : Nat) (h : a = b) : a + 1 = b + 1 := by rw [h]
-- goal a + 1 = b + 1 → rw replaces a with b → b + 1 = b + 1 → closed by rfl

example (a b : Nat) (h : a = b) : a * a = b * b := by rw [h]
-- goal a + 1 = b + 1 → rw replaces a with b → b + 1 = b + 1 → closed by rfl

example (a b c : Nat) (h : a = b) (k : c = 2 * b): a + b = c := by rw [h, k]; omega

example (a: Nat) : a = a + 0 := by rw [Nat.add_zero]

theorem add_zero_ind (n : Nat) : n + 0 = n := by
    induction n with
        | zero => rfl
        | succ k ih => rw[Nat.add_zero] <;> rfl

example (f : ℕ → ℕ) : (fun x => f x) = f := by rfl

example : (fun x => x + 1) 4 = 5 := by rfl

example  (h : z = 0) : (fun x : Nat => x) = (fun y : Nat => y + z) := by rw[h] <;> rfl

def twice (n : Nat) : Nat := 2 * n
example : twice 3 = 6 := rfl

example (b : Nat) (s : Nat → Nat → Nat) :
    Nat.rec (motive := fun _ => Nat)
        b s 0 = b := rfl

example : (let x := 4; x + x) = 8 := rfl

example (n : Nat) :  n + 0 = n := rfl
example (n : Nat) : 0 + n = n := by rw [Nat.add_comm, Nat.add_zero]
