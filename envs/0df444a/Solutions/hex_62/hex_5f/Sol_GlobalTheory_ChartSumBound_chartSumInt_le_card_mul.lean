-- Prove2me | solution 1 for GlobalTheory.ChartSumBound.chartSumInt_le_card_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:28:03.433794+00:00
-- url     : https://prove2.me/submissions/dfb4d11e-25b3-44c3-99b4-243c5f0f5d88

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_2d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartSumIntegralLeMongeAmpere
import Theorems.hex_bf.hex_be.Thm_GlobalTheory_ChartSumBound_move_le
import Theorems.hex_08.hex_e9.Thm_GlobalTheory_ChartSumBound_lintegral_maMeasure_eq
import Theorems.hex_0d.hex_02.Thm_ReciprocityTheory_AnForm_M_existsPartition
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_3b.hex_86.Thm_ReciprocityTheory_AnForm_M_locDensCont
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
theorem _root_.solution :
    ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y]
      [BorelSpace Y] (B : FinHolAtlas n Y) (Ψ : LocPot Y), IsPotential B Ψ → IsPsh B Ψ →
      ∀ (U : Set Y) (g : Y → ℝ≥0∞), Measurable g →
        chartSumInt B Ψ U g ≤ (B.n : ℝ≥0∞) * ∫⁻ y, g y ∂maMeasure B (fun _ => Ψ) := by
  intro n Y _ _ _ _ _ B Ψ hΨ hpsh U g hg
  have hne : Nonempty (ChartPartition B) := existsPartition B
  rw [lintegral_maMeasure_eq B Ψ hΨ hpsh hne g hg]
  have hj : ∀ j, ∫⁻ w in (B.chart j).target ∩ (B.chart j).symm ⁻¹' U,
      g ((B.chart j).symm w) * ‖locDens B (fun _ => Ψ) j w‖ₑ ≤
      ∑ k, ∫⁻ z in (B.chart k).target,
        ENNReal.ofReal (hne.some.χ k ((B.chart k).symm z)) *
          (g ((B.chart k).symm z) * ‖locDens B (fun _ => Ψ) k z‖ₑ) := by
    intro j
    have hTm := (B.chart j).open_target.measurableSet
    have hsm : AEMeasurable (B.chart j).symm (volume.restrict (B.chart j).target) :=
      (B.chart j).continuousOn_symm.aemeasurable hTm
    have hdc := locDensCont B (fun _ => Ψ) (fun _ => hΨ) j
    have hmeas : ∀ k ∈ Finset.univ, AEMeasurable (fun w => ENNReal.ofReal
        (hne.some.χ k ((B.chart j).symm w)) *
        (g ((B.chart j).symm w) * ‖locDens B (fun _ => Ψ) j w‖ₑ))
        (volume.restrict (B.chart j).target) := by
      intro k _
      have hχc : ContinuousOn (fun y => hne.some.χ k ((B.chart j).symm y)) (B.chart j).target := by
        simpa [Function.comp_def] using (hne.some.smooth k j).continuousOn
      exact (hχc.aemeasurable hTm).ennreal_ofReal.mul
        ((hg.comp_aemeasurable hsm).mul (hdc.aemeasurable hTm).enorm)
    calc _ ≤ ∫⁻ w in (B.chart j).target,
          g ((B.chart j).symm w) * ‖locDens B (fun _ => Ψ) j w‖ₑ :=
          lintegral_mono_set Set.inter_subset_left
      _ = ∫⁻ w in (B.chart j).target, ∑ k, ENNReal.ofReal
          (hne.some.χ k ((B.chart j).symm w)) *
            (g ((B.chart j).symm w) * ‖locDens B (fun _ => Ψ) j w‖ₑ) := by
          refine setLIntegral_congr_fun hTm fun w _ => ?_
          rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun k _ => hne.some.nonneg k _),
            hne.some.sum_eq_one, ENNReal.ofReal_one, one_mul]
      _ = ∑ k, ∫⁻ w in (B.chart j).target, ENNReal.ofReal
          (hne.some.χ k ((B.chart j).symm w)) *
            (g ((B.chart j).symm w) * ‖locDens B (fun _ => Ψ) j w‖ₑ) :=
          lintegral_finsetSum' _ hmeas
      _ ≤ _ := Finset.sum_le_sum fun k _ => move_le B Ψ hΨ _ k j (fun y hy =>
          image_eq_zero_of_notMem_tsupport (fun h => hy (hne.some.tsupport_subset k h))) g
  calc chartSumInt B Ψ U g ≤ ∑ _j : Fin B.n, ∑ k, ∫⁻ z in (B.chart k).target,
        ENNReal.ofReal (hne.some.χ k ((B.chart k).symm z)) *
          (g ((B.chart k).symm z) * ‖locDens B (fun _ => Ψ) k z‖ₑ) :=
        Finset.sum_le_sum fun j _ => hj j
    _ = _ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
end GlobalTheory.ChartSumBound
