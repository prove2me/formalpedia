-- Prove2me | solution 1 for DetComplexityPowerSum.Quadratic.claim_3_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:48:13.020304+00:00
-- url     : https://prove2.me/submissions/7ff71edc-d560-47d5-b69e-e8c5497a3f46

import Mathlib
import Definitions.hex_52.hex_fe.Def_DetComplexityPowerSum_Quadratic_KernelNormalizers
open Matrix

open DetComplexityPowerSum.Quadratic

namespace P2M_8c5bbc5f

theorem ker_span {m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ) (hrank : B.rank + 1 = m)
    (v : Fin m → ℂ) (hv : v ≠ 0) (hBv : B *ᵥ v = 0) (w : Fin m → ℂ) (hw : B *ᵥ w = 0) :
    ∃ c : ℂ, w = c • v := by
  have h1 := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have hr : Module.finrank ℂ (LinearMap.range B.mulVecLin) = B.rank := rfl
  rw [hr, Module.finrank_fin_fun] at h1
  have hk : Module.finrank ℂ (LinearMap.ker B.mulVecLin) = 1 := by omega
  have hvk : v ∈ LinearMap.ker B.mulVecLin := by simpa [LinearMap.mem_ker] using hBv
  have hwk : w ∈ LinearMap.ker B.mulVecLin := by simpa [LinearMap.mem_ker] using hw
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨v, hvk⟩ : LinearMap.ker B.mulVecLin)
    (by simpa using hv)).mp hk ⟨w, hwk⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simpa using this.symm

theorem adj_ne_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (hrank : A.rank + 1 = m) :
    A.adjugate ≠ 0 := by
  obtain ⟨V, U, e, hV, hU, hVU⟩ := Matrix.exists_rank_normal_form A
  intro hA
  have h1 : (V * A * U).adjugate = 0 := by
    rw [adjugate_mul_distrib, adjugate_mul_distrib, hA]; simp
  rw [hVU, adjugate_submatrix_equiv_self, ← diagonal_one, ← diagonal_zero, fromBlocks_diagonal,
    adjugate_diagonal] at h1
  have hpos : 0 < Fintype.card (Fin m) - A.rank := by simp; omega
  set i0 : Fin A.rank ⊕ Fin (Fintype.card (Fin m) - A.rank) := Sum.inr ⟨0, hpos⟩ with hi0
  have := congrFun (congrFun h1 (e.symm i0)) (e.symm i0)
  simp only [submatrix_apply, Equiv.apply_symm_apply, diagonal_apply_eq, Matrix.zero_apply] at this
  rw [Finset.prod_eq_zero_iff] at this
  obtain ⟨j, hj, hj0⟩ := this
  rcases j with k | k
  · simp at hj0
  · apply (Finset.mem_erase.mp hj).1
    rw [hi0, Sum.inr.injEq]
    ext
    have := k.isLt
    simp only [Fintype.card_fin] at this
    dsimp only
    omega


theorem main {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (hrank : A.rank + 1 = m)
    (u v : Fin m → ℂ) (hu : u ≠ 0) (hv : v ≠ 0)
    (hleft : u ᵥ* A = 0) (hright : A *ᵥ v = 0) :
    ∃ lam : ℂ, lam ≠ 0 ∧ A.adjugate = lam • vecMulVec v u := by
  have hdet : A.det = 0 := by
    by_contra h
    have := Matrix.rank_of_det_ne_zero h
    simp at this
    omega
  have hAadj : A * A.adjugate = 0 := by rw [mul_adjugate, hdet, zero_smul]
  have hadjA : A.adjugate * A = 0 := by rw [adjugate_mul, hdet, zero_smul]
  have hcol : ∀ j, ∃ c : ℂ, (fun i => A.adjugate i j) = c • v := by
    intro j
    apply ker_span A hrank v hv hright
    ext i
    have := congrFun (congrFun hAadj i) j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  have hrankT : Aᵀ.rank + 1 = m := by rw [rank_transpose]; exact hrank
  have hrow : ∀ i, ∃ d : ℂ, (fun j => A.adjugate i j) = d • u := by
    intro i
    apply ker_span Aᵀ hrankT u hu (by rw [mulVec_transpose]; exact hleft)
    ext k
    have := congrFun (congrFun hadjA i) k
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using this
  choose c hc using hcol
  choose d hd using hrow
  obtain ⟨i0, hi0⟩ : ∃ i0, v i0 ≠ 0 := Function.ne_iff.mp hv
  have key : ∀ i j, A.adjugate i j = d i0 / v i0 * (v i * u j) := by
    intro i j
    have h1 := congrFun (hc j) i
    have h2 := congrFun (hc j) i0
    have h3 := congrFun (hd i0) j
    simp only [Pi.smul_apply, smul_eq_mul] at h1 h2 h3
    rw [h1]
    have hcj : c j = d i0 * u j / v i0 := by
      rw [eq_div_iff hi0, ← h2, ← h3]
    rw [hcj]
    field_simp
  refine ⟨d i0 / v i0, ?_, ?_⟩
  · intro h0
    apply adj_ne_zero A hrank
    ext i j
    rw [key, h0, zero_mul, Matrix.zero_apply]
  · ext i j
    rw [key, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]

end P2M_8c5bbc5f

theorem solution {n m : ℕ} (M₀ : Matrix (Fin m) (Fin m) ℂ)
    (M : Fin n → Matrix (Fin m) (Fin m) ℂ) (a : Fin n → ℂ)
    (hrank : (pencil M₀ M a).rank + 1 = m)
    (u v : Fin m → ℂ) (hu : u ≠ 0) (hv : v ≠ 0)
    (hleft : u ᵥ* pencil M₀ M a = 0) (hright : pencil M₀ M a *ᵥ v = 0) :
    ∃ lam : ℂ, lam ≠ 0 ∧ (pencil M₀ M a).adjugate = lam • vecMulVec v u :=
  P2M_8c5bbc5f.main _ hrank u v hu hv hleft hright
