-- Prove2me | solution 1 for GlobalTheory.maDens_le_prod_of_levi_le_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:21:24.713545+00:00
-- url     : https://prove2.me/submissions/3bad4e88-e6c0-4029-9f3e-15bbe5aecff7

import Mathlib
import Definitions.hex_bd.hex_dd.Def_ReciprocityTheory_AnalyticForms_MaIntEmpty
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_b0.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_LinearIndependentRealOfIntOfDiscrete
import Definitions.hex_e4.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MongeAmpereDensityBound
import Theorems.hex_59.hex_df.Thm_GlobalTheory_HermFrame_leviForm_eq_form_hessC
import Theorems.hex_02.hex_ef.Thm_GlobalTheory_HermFrame_leviForm_self_eq_levi
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
import Theorems.hex_f2.hex_1d.Thm_GlobalTheory_posSemidef_re_det_le_prod_diag
import Theorems.hex_82.hex_66.Thm_ReciprocityTheory_AnForm_A_hessC_isHermitian
import Theorems.hex_1e.hex_31.Thm_ReciprocityTheory_AnForm_A_mdisc_const
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open ReciprocityTheory.AnForm
open GlobalTheory
open scoped ComplexOrder
open Matrix
namespace GlobalTheory
theorem _root_.solution {e : ℕ} (f : (Fin e → ℂ) → ℝ) (z : Fin e → ℂ)
    (c : Fin e → ℝ) (hf : ContDiffAt ℝ 2 f z) (hpos : ∀ w, 0 ≤ levi f z w)
    (hle : ∀ w, levi f z w ≤ ∑ k, c k * ‖w k‖ ^ 2) :
    maDens (fun _ => f) z ≤ (e.factorial : ℝ) * (2 / Real.pi) ^ e * ∏ k, c k := by
  set H := hessC f z with hH

  have hform : ∀ w : Fin e → ℂ, ((levi f z w : ℝ) : ℂ) = HermFrame.form H w w := by
    intro w
    rw [← HermFrame.leviForm_self_eq_levi hf, HermFrame.leviForm_eq_form_hessC hf]
  have hpsd : H.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (ReciprocityTheory.AnForm.A.hessC_isHermitian f z hf)
      fun x => ?_
    have h1 : star x ⬝ᵥ (H *ᵥ x) = ((levi f z (star x) : ℝ) : ℂ) := by
      rw [hform]; simp [HermFrame.form]
    rw [h1]
    exact_mod_cast hpos (star x)
  have hdiag : ∀ k, (H k k).re = levi f z (Pi.single k 1) := by
    intro k
    have h1 := hform (Pi.single k 1)
    have h2 : HermFrame.form H (Pi.single k 1) (Pi.single k 1) = H k k := by
      simp [HermFrame.form, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [h2] at h1
    rw [← h1, Complex.ofReal_re]
  have hck : ∀ k, levi f z (Pi.single k 1) ≤ c k := by
    intro k
    have h := hle (Pi.single k 1)
    have hs : ∑ j, c j * ‖(Pi.single k (1 : ℂ) : Fin e → ℂ) j‖ ^ 2 = c k := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj; simp [Pi.single_apply, hj]
      · simp
    rwa [hs] at h
  have hdet : (H.det).re ≤ ∏ k, c k := by
    have h := GlobalTheory.posSemidef_re_det_le_prod_diag hpsd
    refine h.trans ?_
    refine Finset.prod_le_prod (fun k _ => ?_) fun k _ => ?_
    · change 0 ≤ (H k k).re
      rw [hdiag]; exact hpos _
    · change (H k k).re ≤ c k
      rw [hdiag]; exact hck k
  have hfac : (0 : ℝ) ≤ (e.factorial : ℝ) * (2 / Real.pi) ^ e := by positivity
  unfold maDens
  rw [ReciprocityTheory.AnForm.A.mdisc_const]
  exact mul_le_mul_of_nonneg_left hdet hfac
end GlobalTheory
