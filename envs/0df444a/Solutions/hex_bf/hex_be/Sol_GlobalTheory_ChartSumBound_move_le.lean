-- Prove2me | solution 1 for GlobalTheory.ChartSumBound.move_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:17:32.295897+00:00
-- url     : https://prove2.me/submissions/822c953a-0e56-45ab-b97b-79d860181fbc

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_2d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartSumIntegralLeMongeAmpere
import Theorems.hex_41.hex_70.Thm_ReciprocityTheory_AnForm_A_det_jacC
import Theorems.hex_fc.hex_7b.Thm_ReciprocityTheory_AnForm_A_lintegral_image_eq_lintegral_normSq_det_mul
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_d9.hex_96.Thm_ReciprocityTheory_AnForm_M_locDensChart
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
open GlobalTheory GlobalTheory.ChartSumBound
namespace GlobalTheory.ChartSumBound
theorem _root_.solution {n : ℕ} {Y : Type} [TopologicalSpace Y]
    (B : FinHolAtlas n Y) (Ψ : LocPot Y) (hΨ : IsPotential B Ψ) (χ : Y → ℝ)
    (k j : Fin B.n) (hsupp : ∀ y, y ∉ (B.chart k).source → χ y = 0) (g : Y → ℝ≥0∞) :
    ∫⁻ w in (B.chart j).target, ENNReal.ofReal (χ ((B.chart j).symm w)) *
        (g ((B.chart j).symm w) * ‖locDens B (fun _ => Ψ) j w‖ₑ) ≤
      ∫⁻ z in (B.chart k).target, ENNReal.ofReal (χ ((B.chart k).symm z)) *
        (g ((B.chart k).symm z) * ‖locDens B (fun _ => Ψ) k z‖ₑ) := by
  set cj := B.chart j with hcj
  set ck := B.chart k with hck
  set O := ck.target ∩ ck.symm ⁻¹' cj.source with hOdef
  set O' := cj.target ∩ cj.symm ⁻¹' ck.source with hO'def
  have hO : IsOpen O := ck.continuousOn_symm.isOpen_inter_preimage ck.open_target cj.open_source
  have hO' : IsOpen O' := cj.continuousOn_symm.isOpen_inter_preimage cj.open_target ck.open_source
  have hτ : AnalyticOnNhd ℂ (cj ∘ ck.symm) O := B.holo k j
  have hinj : Set.InjOn (cj ∘ ck.symm) O := by
    intro a ha b hb hab
    exact ck.symm.injOn ha.1 hb.1 (cj.injOn ha.2 hb.2 hab)
  have himg : (cj ∘ ck.symm) '' O = O' := by
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨cj.map_source hz.2, ?_⟩
      show cj.symm (cj (ck.symm z)) ∈ ck.source
      rw [cj.left_inv hz.2]; exact ck.map_target hz.1
    · rintro ⟨hw, h2⟩
      refine ⟨ck (cj.symm w), ⟨ck.map_source h2, ?_⟩, ?_⟩
      · show ck.symm (ck (cj.symm w)) ∈ cj.source
        rw [ck.left_inv h2]; exact cj.map_target hw
      · show cj (ck.symm (ck (cj.symm w))) = w
        rw [ck.left_inv h2, cj.right_inv hw]
  set F : (Fin n → ℂ) → ℝ≥0∞ := fun w => ENNReal.ofReal (χ (cj.symm w)) *
        (g (cj.symm w) * ‖locDens B (fun _ => Ψ) j w‖ₑ) with hF
  have h1 : ∫⁻ w in cj.target, F w = ∫⁻ w in cj.target, O'.indicator F w := by
    refine setLIntegral_congr_fun cj.open_target.measurableSet fun w hw => ?_
    by_cases hwO : w ∈ O'
    · rw [Set.indicator_of_mem hwO]
    · rw [Set.indicator_of_notMem hwO]
      have : cj.symm w ∉ ck.source := fun h => hwO ⟨hw, h⟩
      simp [hF, hsupp _ this]
  have h2 : ∫⁻ w in cj.target, O'.indicator F w ≤ ∫⁻ w in O', F w := by
    rw [setLIntegral_indicator hO'.measurableSet]
    exact lintegral_mono_set Set.inter_subset_left
  have h3 : ∫⁻ w in O', F w = ∫⁻ z in O, ENNReal.ofReal (χ (ck.symm z)) *
        (g (ck.symm z) * ‖locDens B (fun _ => Ψ) k z‖ₑ) := by
    rw [← himg, ReciprocityTheory.AnForm.A.lintegral_image_eq_lintegral_normSq_det_mul _ _ hO hτ hinj]
    refine setLIntegral_congr_fun hO.measurableSet fun z hz => ?_
    have hz2 : ck.symm z ∈ cj.source := hz.2
    have hl := locDensChart B (fun _ => Ψ) (fun _ => hΨ) k j z hz.1 hz2
    have hs : cj.symm ((cj ∘ ck.symm) z) = ck.symm z := by
      simp only [Function.comp_apply]; exact cj.left_inv hz2
    simp only [hF, hs]
    rw [ReciprocityTheory.AnForm.A.det_jacC, Complex.normSq_eq_norm_sq, hl, enorm_mul,
      Real.enorm_eq_ofReal (sq_nonneg _)]
    simp only [Function.comp_apply]
    ring
  calc ∫⁻ w in cj.target, F w ≤ ∫⁻ w in O', F w := h1 ▸ h2
    _ = _ := h3
    _ ≤ _ := lintegral_mono_set Set.inter_subset_left
end GlobalTheory.ChartSumBound
