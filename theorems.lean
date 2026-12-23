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
