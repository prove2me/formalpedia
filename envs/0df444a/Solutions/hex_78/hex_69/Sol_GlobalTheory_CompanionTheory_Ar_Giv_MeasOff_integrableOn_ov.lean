-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.MeasOff.integrableOn_ov
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:39:52.884214+00:00
-- url     : https://prove2.me/submissions/ee5dd359-66ac-4fd8-867c-fcec6f5d8d22

import Mathlib
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_b1.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocDensAddOfFunContinuousOn
import Definitions.hex_05.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedDensityNonnegOffNullSet
import Theorems.hex_47.hex_f6.Thm_GlobalTheory_CompanionTheory_Ar_Giv_MeasOff_isOpen_ov
import Theorems.hex_51.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_Giv_MeasOff_chi_continuousOn
import Theorems.hex_9d.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_Giv_MeasOff_lintegral_chart_le
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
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
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GlobalTheory.CompanionTheory.Ar.Giv.MeasOff
variable {e : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
namespace GlobalTheory.CompanionTheory.Ar.Giv.MeasOff
theorem _root_.solution (A : FinHolAtlas e X) (P : ChartPartition A) {U : Set X}
    (Φ : Fin e → LocPot X) (hU : IsOpen U)
    (hcont : ∀ j, ContinuousOn (locDens A Φ j) (ov A U j))
    (hnn : ∀ j, ∀ y ∈ ov A U j, 0 ≤ locDens A Φ j y)
    (hch : ∀ j k, ∀ y ∈ ov A U j, (A.chart j).symm y ∈ (A.chart k).source →
      locDens A Φ j y = locDens A Φ k (A.chart k ((A.chart j).symm y)) *
        Complex.normSq (ReciprocityTheory.AnForm.A.jacC (A.chart k ∘ (A.chart j).symm) y).det)
    {G : X → ℝ} (hG : Measurable G)
    (hI : ∀ k, IntegrableOn (fun y => G ((A.chart k).symm y) *
      (P.χ k ((A.chart k).symm y) * locDens A Φ k y)) (ov A U k)) (j : Fin A.n) :
    IntegrableOn (fun y => G ((A.chart j).symm y) * locDens A Φ j y) (ov A U j) := by
  have hVm := (isOpen_ov A hU j).measurableSet
  have hsm : AEMeasurable (A.chart j).symm (volume.restrict (ov A U j)) :=
    ((A.chart j).continuousOn_symm.mono Set.inter_subset_left).aemeasurable hVm
  have hdm : AEMeasurable (locDens A Φ j) (volume.restrict (ov A U j)) :=
    (hcont j).aemeasurable hVm
  have hGm : AEMeasurable (fun y => G ((A.chart j).symm y)) (volume.restrict (ov A U j)) :=
    hG.comp_aemeasurable hsm
  refine ⟨(hGm.mul hdm).aestronglyMeasurable, ?_⟩
  set H : Fin A.n → X → ENNReal := fun k x => ‖G x‖ₑ * ENNReal.ofReal (P.χ k x) with hHd
  have hsum : ∀ x, ∑ k, ENNReal.ofReal (P.χ k x) = 1 := fun x => by
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => P.nonneg k x, P.sum_eq_one, ENNReal.ofReal_one]
  have hpt : ∫⁻ y in ov A U j, ‖G ((A.chart j).symm y) * locDens A Φ j y‖ₑ =
      ∫⁻ y in ov A U j, ∑ k, H k ((A.chart j).symm y) * ENNReal.ofReal (locDens A Φ j y) := by
    refine setLIntegral_congr_fun hVm fun y hy => ?_
    simp only [hHd]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_one, enorm_mul,
      Real.enorm_of_nonneg (hnn j y hy)]
  have hHm : ∀ k, AEMeasurable (fun y => H k ((A.chart j).symm y) *
      ENNReal.ofReal (locDens A Φ j y)) (volume.restrict (ov A U j)) := fun k =>
    ((hGm.enorm).mul ((((chi_continuousOn P k j).mono Set.inter_subset_left).aemeasurable
      hVm).ennreal_ofReal)).mul hdm.ennreal_ofReal
  show ∫⁻ y in ov A U j, ‖G ((A.chart j).symm y) * locDens A Φ j y‖ₑ < ⊤
  rw [hpt, lintegral_finset_sum' _ fun k _ => hHm k]
  refine ENNReal.sum_lt_top.2 fun k _ => ?_
  refine (lintegral_chart_le A Φ hU hnn hch j k (H k) fun x hx => ?_).trans_lt ?_
  · have : x ∉ tsupport (P.χ k) := fun h => hx (P.tsupport_subset k h)
    simp [hHd, image_eq_zero_of_notMem_tsupport this]
  · have hk := (hI k).2
    have hcg : ∫⁻ z in ov A U k, H k ((A.chart k).symm z) * ENNReal.ofReal (locDens A Φ k z) =
        ∫⁻ z in ov A U k, ‖G ((A.chart k).symm z) *
          (P.χ k ((A.chart k).symm z) * locDens A Φ k z)‖ₑ := by
      refine setLIntegral_congr_fun (isOpen_ov A hU k).measurableSet fun z hz => ?_
      simp only [hHd]
      rw [enorm_mul, enorm_mul, Real.enorm_of_nonneg (hnn k z hz),
        Real.enorm_of_nonneg (P.nonneg k _), mul_assoc]
    rw [hcg]
    exact hk
end GlobalTheory.CompanionTheory.Ar.Giv.MeasOff
