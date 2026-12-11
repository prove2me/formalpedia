-- Prove2me | solution 1 for Golovanov2026ParallelSum.det_add_vecMulVec
-- status  : ACCEPTED   (prove)
-- author  : @intro_user0204
-- created : 2026-12-11T16:26:54.944598+00:00
-- url     : https://prove2.me/submissions/c1855aba-fc9b-47d5-b4d2-d3a618f40f79

import Mathlib

open Matrix Polynomial
open scoped BigOperators

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

/-! ### The rank-one determinant identity

`det (M + u wᵀ) = det M + w ⬝ adj(M) u`, for an arbitrary commutative ring. Mathlib has
this only under the extra hypothesis that `M.det` is a unit; the proof uses the first-order
expansion of the determinant as a multilinear map in the rows. -/

theorem solution (M : Matrix n n R) (u w : n → R) :
    (M + vecMulVec u w).det = M.det + w ⬝ᵥ (M.adjugate *ᵥ u) := by
  classical
  let f : MultilinearMap R (fun _ : n => (n → R)) R :=
    (Matrix.detRowAlternating : (n → R) [⋀^n]→ₗ[R] R).toMultilinearMap
  have hf : ∀ rows : n → (n → R), f rows = (Matrix.of rows).det := fun rows => rfl
  let x : n → (n → R) := fun i => M i
  let h : n → (n → R) := fun i => u i • w
  have hx : Matrix.of (x + h) = M + vecMulVec u w := by
    ext i j
    simp [x, h, vecMulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hgoal : (M + vecMulVec u w).det = f (x + h) := by
    rw [← hx, hf]
  rw [hgoal]
  have hmain := MultilinearMap.map_add_eq_map_add_linearDeriv_add f x h
  rw [hmain]
  have hxdet : f x = M.det := by
    rw [hf]
    rfl
  have hsecond : (f.linearDeriv x) h = ∑ i, u i * (M.updateRow i w).det := by
    rw [MultilinearMap.linearDeriv_apply]
    refine Finset.sum_congr rfl ?_
    intro i _
    have hupd : Matrix.of (Function.update x i (h i)) = M.updateRow i (u i • w) := by
      ext a b
      by_cases ha : a = i
      · subst ha; simp [x, h, Function.update, Matrix.updateRow]
      · simp [x, h, Function.update, Matrix.updateRow, ha]
    rw [hf, hupd, Matrix.det_updateRow_smul]
  have hthird : (∑ s ∈ (Finset.univ : Finset (Finset n)).filter (fun s => 2 ≤ s.card), f (s.piecewise h x)) = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    rw [Finset.mem_filter] at hs
    obtain ⟨-, hs2⟩ := hs
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
    have hfac : f (s.piecewise h x) =
        (∏ i ∈ s, u i) • f (s.piecewise (fun _ => w) x) := by
      have := MultilinearMap.map_piecewise_smul f u (s.piecewise (fun _ => w) x) s
      convert this using 2
      ext k
      by_cases hk : k ∈ s
      · simp [h, hk]
      · simp [h, hk]
    rw [hfac]
    have hzero : f (s.piecewise (fun _ => w) x) = 0 := by
      rw [hf]
      apply Matrix.det_zero_of_row_eq hij
      funext k
      simp only [Matrix.of_apply]
      rw [Finset.piecewise_eq_of_mem s (fun _ => w) x hi,
        Finset.piecewise_eq_of_mem s (fun _ => w) x hj]
    rw [hzero, smul_zero]
  have hsum2 : ∑ i, u i * (M.updateRow i w).det = w ⬝ᵥ (M.adjugate *ᵥ u) := by
    have hrow : ∀ i, (M.updateRow i w).det = ∑ j, M.adjugate j i * w j := by
      intro i
      rw [← Matrix.cramer_transpose_apply]
      rw [Matrix.cramer_eq_adjugate_mulVec]
      have h : Mᵀ.adjugate = M.adjugateᵀ := (Matrix.adjugate_transpose M).symm
      rw [h]
      simp [mulVec, dotProduct, mul_comm]
    simp_rw [hrow]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hxdet, hsecond, hthird, hsum2]
  abel
