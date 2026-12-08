-- Prove2me | solution 1 for GongMSD.lemma_A_3
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T15:22:33.680287+00:00
-- url     : https://prove2.me/submissions/659a0259-b6d0-47b4-adcc-3d12fb74e508

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators
open GongMSD

/-- **Lemma A.3** (arXiv:2608.09727v1, p. 63; stated over any field). If `s ∈ F^m` has no zero entry
and every two rows `a_i, a_j` of `A` (including `i = j`) satisfy `Σ_l a_{il} a_{jl} s_l = 0`, then
`rank A ≤ ⌊m/2⌋`. -/
theorem solution {F : Type*} [Field F] {r m : ℕ} (sv : Fin m → F) (hs : ∀ l, sv l ≠ 0)
    (A : Matrix (Fin r) (Fin m) F) (hA : ∀ i j, ∑ l, A i l * A j l * sv l = 0) :
    A.rank ≤ m / 2 := by
  classical
  have hD : IsUnit (Matrix.diagonal sv).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun l _ => hs l
  have hzero : A * (Matrix.diagonal sv * Aᵀ) = 0 := by
    ext i j
    rw [← Matrix.mul_assoc, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.zero_apply]
    rw [← hA i j]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hrk : (Matrix.diagonal sv * Aᵀ).rank = A.rank := by
    rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ hD, Matrix.rank_transpose]
  have hle : LinearMap.range (Matrix.diagonal sv * Aᵀ).mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    rintro x ⟨y, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hzero,
      Matrix.zero_mulVec]
  have h1 := Submodule.finrank_mono hle
  have h2 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  simp only [Module.finrank_fin_fun] at h2
  have h3 : (Matrix.diagonal sv * Aᵀ).rank = Module.finrank F (LinearMap.range (Matrix.diagonal sv * Aᵀ).mulVecLin) := rfl
  have h4 : A.rank = Module.finrank F (LinearMap.range A.mulVecLin) := rfl
  omega


