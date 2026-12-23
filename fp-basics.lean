-- f : Nat -> C
-- f 0 = base
-- f (n+1) = step n (f n)

#check fun x : Nat => x + 1
#check fun x y : Nat => x + y
#check (fun x y : Nat => x + y) 3 4

def double : Nat -> Nat := fun x => 2 * x
def inc : Nat -> Nat := fun x => x + 1

def add (x y : Nat) : Nat := x + y
def addTen : Nat -> Nat := add 10

#eval addTen 53
#eval double 23
#eval inc 45

def compose {α β γ : Type} (f : β → γ) (g : α → β) : α → γ := fun x => f (g x)
#eval compose double inc 20   -- expect 42
#eval compose inc (compose double addTen) 34

inductive Light where
  | red | green | yellow
  deriving Repr

def Light.next : Light -> Light
  | .red => .green
  | .green => .yellow
  | .yellow => .red

#eval Light.next .red
#eval Light.next .yellow

def getOr {a : Type} (default : a) : Option a -> a
  | some x => x
  | none => default
#eval getOr 0 (some 7)
#eval getOr 0 none

def myLength {α : Type}: List α → Nat
  | [] => 0
  | _ :: xs => 1 + myLength xs
#eval myLength [1, 2, 3]

def mySum : List Nat → Nat
  | [] => 0        -- base case: sum of empty list
  | x :: xs => x + mySum xs   -- step case: head x, tail xs
#eval mySum [1, 2, 3, 4]  -- expect 10

def myReverse {α : Type} : List α → List α
  | [] => []
  | x :: xs => (myReverse xs) ++ [x]   -- hint: xs ++ [x] appends at the end
#eval myReverse [1, 2, 3]  -- expect [3, 2, 1]
#eval [2]
#eval myReverse [3,2]


def myMap {α β : Type} (f : α → β) : List α → List β
  | [] => []
  | x :: xs => f x :: myMap f xs
#eval myMap (fun n => n * 2) [1, 2, 3]  -- expect [2, 4, 6]
#eval myMap (fun n => n*n) [2, 4, 5] -- expect [4, 16, 25]
#eval myMap (fun n => n % 2 == 0) [3, 11, 4] -- expect [false, false, true]

def myFilter {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs => if p x then x :: myFilter p xs else myFilter p xs
  -- hint: if p x then ... else ...
#eval myFilter (fun x => x % 2 == 0) [1, 2, 3, 4]  -- expect [2, 4]

def myFoldr {α β : Type} (f : α → β → β) (init : β) : List α → β
  | [] => init
  | x :: xs => f x (myFoldr f init xs)


def sumViaFold : List Nat → Nat := myFoldr add 0
--def lengthViaFold {α : Type} : List α → Nat := sorry
def lengthViaFold {α : Type} : List α → Nat := myFoldr (fun _ acc => acc + 1) 0
#eval sumViaFold [1, 2, 3, 4]     -- expect 10
#eval lengthViaFold [1, 2, 3]     -- expect 3
#eval lengthViaFold [3, 4, -2, 1] -- expect 4

-- 5.1 Sum of squares of the even numbers, using myMap/myFilter/myFoldr
def sumSqEvens : List Nat → Nat := sumViaFold ∘ myMap (fun x => x * x) ∘ myFilter (fun x => x % 2 == 0)
#eval sumSqEvens [1, 2, 3, 4]  -- expect 4 + 16 = 20
