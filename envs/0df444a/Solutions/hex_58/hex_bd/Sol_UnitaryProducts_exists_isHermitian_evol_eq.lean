-- Prove2me | solution 1 for UnitaryProducts.exists_isHermitian_evol_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:16:14.82342+00:00
-- url     : https://prove2.me/submissions/beedb1f5-7489-441f-b9f4-5e9a94d5acd9

module
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Theorems.hex_aa.hex_5b.Thm_UnitaryProducts_continuousOn_argBranch
public import Theorems.hex_65.hex_66.Thm_UnitaryProducts_exp_mul_I_mem_argDomain
public import Theorems.hex_46.hex_73.Thm_UnitaryProducts_argBranch_exp_mul_I
public import Theorems.hex_00.hex_71.Thm_UnitaryProducts_conj_argBranch
public import Theorems.hex_8c.hex_6a.Thm_UnitaryProducts_exp_neg_I_mul_argBranch

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set Real UnitaryProducts.Corrector
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {U : 𝕄} {α r : ℝ} (hr0 : 0 ≤ r) (hr : r < π)
    (hU : star U * U = 1)
    (hspec : ∀ z ∈ spectrum ℂ U, ∃ θ ∈ Icc (α - r) (α + r), z = Complex.exp ((θ : ℂ) * I)) :
    ∃ A : 𝕄, A.IsHermitian ∧ ‖A - ((-α : ℝ) : ℂ) • 1‖ ≤ r ∧ evol A 1 = U := by
  have hnormal : IsStarNormal U :=
    ⟨by change star U * U = U * star U; rw [hU, mul_eq_one_comm.mp hU]⟩
  have hdom : ∀ z ∈ spectrum ℂ U, z ∈ argDomain α := by
    intro z hz
    obtain ⟨θ, hθ, rfl⟩ := hspec z hz
    exact exp_mul_I_mem_argDomain (abs_lt.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
  have hcont : ContinuousOn (argBranch α) (spectrum ℂ U) :=
    (continuousOn_argBranch α).mono hdom
  refine ⟨cfc (argBranch α) U, ?_, ?_, ?_⟩
  · rw [Matrix.isHermitian_iff_isSelfAdjoint]
    exact (cfc_star (argBranch α) U).symm.trans (cfc_congr fun z _ ↦ conj_argBranch α z)
  · have hc : ((-α : ℝ) : ℂ) • (1 : 𝕄) = algebraMap ℂ 𝕄 ((-α : ℝ) : ℂ) :=
      (Algebra.algebraMap_eq_smul_one _).symm
    rw [hc, ← cfc_const ((-α : ℝ) : ℂ) U, ← cfc_sub _ _ _ hcont continuousOn_const]
    refine norm_cfc_le hr0 ?_
    intro z hz
    obtain ⟨θ, hθ, rfl⟩ := hspec z hz
    have habs : |θ - α| < π := abs_lt.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    rw [argBranch_exp_mul_I habs,
      show -(θ : ℂ) - ((-α : ℝ) : ℂ) = ((α - θ : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  · have hsmul : cfc (fun z ↦ -I * argBranch α z) U = (-I) • cfc (argBranch α) U := by
      simpa [smul_eq_mul] using cfc_smul (S := ℂ) (-I) (argBranch α) U
    have hcomp : cfc (fun z ↦ Complex.exp (-I * argBranch α z)) U
        = cfc Complex.exp (cfc (fun z ↦ -I * argBranch α z) U) :=
      cfc_comp (R := ℂ) Complex.exp (fun z ↦ -I * argBranch α z) U hnormal
        Complex.continuous_exp.continuousOn (continuousOn_const.mul hcont)
    have hid : cfc (fun z ↦ Complex.exp (-I * argBranch α z)) U = U := by
      refine (cfc_congr fun z hz ↦ ?_).trans (cfc_id ℂ U)
      obtain ⟨θ, _, rfl⟩ := hspec z hz
      exact exp_neg_I_mul_argBranch (by simp [Complex.norm_exp])
    rw [evol, one_smul, ← hsmul, ← CFC.complex_exp_eq_normedSpace_exp, ← hcomp, hid]
end UnitaryProducts
