-- Prove2me | solution 1 for Auto.cone_sqfct_estimate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:59:34.56329+00:00
-- url     : https://prove2.me/submissions/2a69f50a-5795-420f-a4d0-d9baaef4986f

module
public import Definitions.hex_db.hex_96.Def_LeanSuperorthogonality_Defs
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Definitions.hex_6c.hex_cc.Def_LeanSuperorthogonality_Auto_Theorems
public import Theorems.hex_7f.hex_3f.Thm_Auto_sqfct_eq_sqFun
public import Theorems.hex_68.hex_50.Thm_Auto_cdwConst_le_46
public import Theorems.hex_25.hex_c0.Thm_Auto_conic_sector_subset_capSector
public import Theorems.hex_37.hex_9c.Thm_Auto_cdw_theorem_1_4
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_c6.hex_37.Thm_Auto_memLp_sqFun
public import Theorems.hex_4f.hex_bd.Thm_Auto_nrmS_nonneg
public import Theorems.hex_5b.hex_25.Thm_Auto_psiScaled_apply
public import Theorems.hex_ba.hex_06.Thm_Auto_sqFun_nonneg
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.psiScaled_apply
attribute [local simp] Auto.symForm_self



set_option autoImplicit true
@[expose] public section
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Auto
open MeasureTheory
open scoped ContDiff
variable {α : Type*} [MeasurableSpace α]
open FourierTransform SchwartzMap LineDeriv
namespace Auto
theorem _root_.solution {N : ℕ}
    {f : Fin N → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)}
    (hf : ∀ j, Function.support (fourier (f j)) ⊆ Superorthogonal.CDW.conic_sector j) :
    eLpNorm (∑ j, f j) 4 volume ≤
      ENNReal.ofReal (46 * (1 + Real.log N) ^ ((1 : ℝ) / 4)) *
        eLpNorm (Superorthogonal.sqfct (fun j x ↦ f j x)) 4 volume := by
  have hleft : eLpNorm (∑ j, f j) 4 volume =
      ENNReal.ofReal (nrm4 volume (fun x ↦ ∑ j, f j x)) := by
    have he : (∑ j, (f j : EuclideanSpace ℝ (Fin 3) → ℂ)) =
        ⇑(∑ j, f j : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) := by
      ext x
      simp
    rw [he]
    rw [((∑ j, f j).memLp 4 volume).eLpNorm_eq_integral_rpow_norm
      (by norm_num) (by norm_num)]
    simp [nrm4, pow4, one_div, SchwartzMap.sum_apply]
  have hright : eLpNorm (Superorthogonal.sqfct (fun j x ↦ f j x)) 4 volume =
      ENNReal.ofReal (nrmS volume (fun j x ↦ f j x)) := by
    rw [sqfct_eq_sqFun,
      (memLp_sqFun (fun j ↦ (f j).memLp 4 volume)).eLpNorm_eq_integral_rpow_norm
        (by norm_num) (by norm_num)]
    simp [nrmS, pow4S, Real.norm_of_nonneg (sqFun_nonneg _ _), one_div]
  rw [hleft, hright, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  by_cases hN : 2 ≤ N
  · have h := cdw_theorem_1_4 hN f (fun j ↦ (hf j).trans (conic_sector_subset_capSector j))
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right cdwConst_le_46 (by positivity)) (nrmS_nonneg _ _)
  · interval_cases N
    · simpa [nrm4, pow4] using nrmS_nonneg volume (fun j x ↦ f j x)
    · have he : nrm4 volume (fun x ↦ ∑ j, f j x) = nrmS volume (fun j x ↦ f j x) := by
        simp [nrm4, pow4, nrmS, pow4S, sqFun]
      rw [he]
      norm_num
      nlinarith [nrmS_nonneg volume (fun j x ↦ f j x)]
end Auto
