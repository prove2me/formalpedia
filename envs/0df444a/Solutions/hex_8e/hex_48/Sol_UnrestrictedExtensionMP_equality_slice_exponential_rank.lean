-- Prove2me | solution 1 for UnrestrictedExtensionMP.equality_slice_exponential_rank
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-02T14:53:43.099818+00:00
-- url     : https://prove2.me/submissions/69674e08-ab9b-402e-9fa7-c4d6a96ddb64

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fintype.Pi

private lemma rowConstant {K X Y : Type} [Field K] [Fintype Y] (a : X → K)
    (x : X) (y : Y) (hx : a x = 1) : Matrix.rank (m := X) (n := Y) (fun i _ => a i) = 1 := by
  classical
  let M : Matrix X Y K := fun i _ => a i
  have outer : M = Matrix.vecMulVec a (fun _ : Y => (1:K)) := by ext i j; simp [M,Matrix.vecMulVec]
  have hi : M.rank ≤ 1 := outer ▸ Matrix.rank_vecMulVec_le _ _
  have minor : M.submatrix (fun _ : Unit => x) (fun _ : Unit => y) = (1 : Matrix Unit Unit K) := by
    ext i j; cases i; cases j; simpa [M,Matrix.submatrix] using hx
  have lo := M.rank_submatrix_le (fun _ : Unit => x) (fun _ : Unit => y)
  rw [minor, Matrix.rank_one] at lo
  exact Nat.le_antisymm hi (by simpa using lo)

theorem solution :
  ∀ (K : Type) [Field K] (m : ℕ),
    let X := Fin m → Bool
    let A : Matrix (Bool × X) X K := fun t _ => if t.1 then 1 else 0
    let H : Matrix (Bool × X) X K := fun t y => if t.1 = true → (t.1 = true ∨ t.2 = y) then 1 else 0
    let B : Matrix (Bool × X) X K := fun t y => if t.1 = true ∨ t.2 = y then 1 else 0
    (∀ t y, A t y = 1 → H t y = 1 → B t y = 1) ∧
      A.rank = 1 ∧ H.rank = 1 ∧ B.rank = 2^m ∧
      B.submatrix (fun x => (false,x)) id = 1 ∧ (∀ x y, B (true,x) y = 1) ∧
      A.transpose.rank = 1 ∧ H.transpose.rank = 1 ∧ B.transpose.rank = 2^m := by
  intro K _ m
  classical
  let X := Fin m → Bool
  let z : X := fun _ => false
  let A : Matrix (Bool × X) X K := fun t _ => if t.1 then 1 else 0
  let H : Matrix (Bool × X) X K := fun t y => if t.1 = true → (t.1 = true ∨ t.2 = y) then 1 else 0
  let B : Matrix (Bool × X) X K := fun t y => if t.1 = true ∨ t.2 = y then 1 else 0
  have ha : A.rank = 1 := rowConstant (fun t : Bool × X => if t.1 then (1:K) else 0) (true,z) z rfl
  have allOnes : H = ((fun _ _ => (1:K)) : Matrix (Bool × X) X K) := by
    ext ⟨b,x⟩ y; cases b <;> simp [H]
  have hh : H.rank = 1 := allOnes ▸ rowConstant (fun _ : Bool × X => (1:K)) (true,z) z rfl
  have minor : B.submatrix (fun x => (false,x)) id = (1 : Matrix X X K) := by
    ext x y; simp [B,Matrix.submatrix,Matrix.one_apply]
  have hb : B.rank = 2^m := by
    have lo := B.rank_submatrix_le (fun x => (false,x)) id
    rw [minor,Matrix.rank_one] at lo
    have card : Fintype.card X = 2^m := by simp [X]
    exact Nat.le_antisymm (B.rank_le_card_width.trans_eq card) (card ▸ lo)
  change (∀ t y, A t y = 1 → H t y = 1 → B t y = 1) ∧ _
  refine ⟨?_,ha,hh,hb,minor,?_,?_,?_,?_⟩
  · rintro ⟨b,x⟩ y hz _; cases b <;> simp_all [A,B]
  · intro x y; simp [B]
  · exact A.rank_transpose.trans ha
  · exact H.rank_transpose.trans hh
  · exact B.rank_transpose.trans hb
