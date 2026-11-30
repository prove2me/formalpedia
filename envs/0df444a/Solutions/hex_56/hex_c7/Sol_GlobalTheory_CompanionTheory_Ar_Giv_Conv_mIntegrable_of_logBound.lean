-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.Conv.mIntegrable_of_logBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:18:54.628368+00:00
-- url     : https://prove2.me/submissions/cd69b317-f155-4f97-8b30-4d2d88c965e0

import Mathlib
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_b7.hex_5b.Def_ReciprocityTheory_AnalyticForms_LeviForms_MixedIntegralInclusionExclusion
import Definitions.hex_fe.hex_4b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInt
import Definitions.hex_5b.hex_07.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureB
import Definitions.hex_19.hex_fa.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Partition
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_b1.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocDensAddOfFunContinuousOn
import Definitions.hex_ef.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalDensityInclusionExclusionStatement
import Definitions.hex_4c.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularChartDataPropertiesStatement
import Definitions.hex_85.hex_de.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedEnergyUniformBoundStatement
import Definitions.hex_dd.hex_03.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralRegularizedConvergenceStatement
import Definitions.hex_c2.hex_26.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralTendstoOffDivisor
import Theorems.hex_55.hex_dd.Thm_GlobalTheory_T_regular_chart_data_properties
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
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
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.Conv
open GroundTheory.Heights₂.Heights.AnalyticLimit (TailLogBound tail)
namespace GlobalTheory.CompanionTheory.Ar.Giv.Conv
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : FinHolAtlas e X) (R : GroundTheory.Heights₂.Heights.Regular.RegChartData A)
    (Φ : Fin e → LocPot X) (CE C : ℝ) (g : X → ℝ) (hΦ : ∀ i, IsPotential A (Φ i))
    (hdens : ∀ j, ∀ y ∈ (A.chart j).target, (A.chart j).symm y ∈ R.Yo → 0 ≤ locDens A Φ j y)
    (hT : TailLogBound A R.Yo R.r Φ CE)
    (hg : @Measurable X ℝ (borel X) _ (R.Yo.indicator g))
    (hgb : ∀ x ∈ R.Yo, |g x| ≤ C + C * Real.log (R.r x)) : MIntegrable A Φ g := by
  intro j K hK hKc
  letI : MeasurableSpace X := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  obtain ⟨-, hnull, -, -⟩ := GlobalTheory.T.regular_chart_data_properties e X A R
  have hKm := hKc.measurableSet
  have hD : IntegrableOn (locDens A Φ j) K := ((locDensCont A Φ hΦ j).mono hK).integrableOn_compact hKc
  have hTl := (hT (Real.exp 1) le_rfl).1 j K hK hKc
  have hae : ∀ᵐ y ∂(volume.restrict K), y ∈ K ∧ (A.chart j).symm y ∈ R.Yo := by
    refine (ae_restrict_iff' hKm).2 ?_
    have h0 : ∀ᵐ y ∂(volume : Measure (Fin e → ℂ)), y ∈ (A.chart j).target →
        (A.chart j).symm y ∈ R.Yo := by
      rw [ae_iff]
      refine measure_mono_null ?_ (hnull j)
      intro y hy
      simp only [Set.mem_setOf_eq, Classical.not_imp] at hy
      exact ⟨hy.1, hy.2⟩
    filter_upwards [h0] with y hy hyK
    exact ⟨hyK, hy (hK hyK)⟩
  have hsm : AEMeasurable (A.chart j).symm (volume.restrict K) :=
    ((A.chart j).continuousOn_symm.mono hK).aemeasurable hKm
  have hm1 : AEStronglyMeasurable (fun y => g ((A.chart j).symm y)) (volume.restrict K) := by
    refine (hg.comp_aemeasurable hsm).aestronglyMeasurable.congr ?_
    filter_upwards [hae] with y hy
    simp [Function.comp, Set.indicator_of_mem hy.2]
  have hb : Integrable (fun y => 2 * |C| * locDens A Φ j y + 2 * |C| *
      ((tail R.Yo R.r (Real.exp 1)).indicator (fun x => Real.log (R.r x)) ((A.chart j).symm y) *
        locDens A Φ j y)) (volume.restrict K) :=
    (hD.const_mul _).add (hTl.const_mul _)
  refine hb.mono' (hm1.mul hD.aestronglyMeasurable) ?_
  filter_upwards [hae] with y hy
  have hd := hdens j y (hK hy.1) hy.2
  have hL := Real.log_nonneg (R.one_le_r _ hy.2)
  have hC := hgb _ hy.2
  have hC' : C + C * Real.log (R.r ((A.chart j).symm y)) ≤
      |C| + |C| * Real.log (R.r ((A.chart j).symm y)) :=
    add_le_add (le_abs_self C) (mul_le_mul_of_nonneg_right (le_abs_self C) hL)
  have hc0 := abs_nonneg C
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hd]
  have key : |g ((A.chart j).symm y)| ≤ 2 * |C| + 2 * |C| *
      (tail R.Yo R.r (Real.exp 1)).indicator (fun x => Real.log (R.r x)) ((A.chart j).symm y) := by
    by_cases hr : Real.exp 1 ≤ R.r ((A.chart j).symm y)
    · rw [Set.indicator_of_mem (show _ ∈ tail R.Yo R.r (Real.exp 1) from ⟨hy.2, hr⟩)]
      nlinarith
    · rw [Set.indicator_of_notMem (fun h => hr h.2)]
      have hl1 : Real.log (R.r ((A.chart j).symm y)) ≤ 1 := by
        rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (R.one_le_r _ hy.2))]
        exact (not_le.1 hr).le
      nlinarith
  calc |g ((A.chart j).symm y)| * locDens A Φ j y
      ≤ (2 * |C| + 2 * |C| *
        (tail R.Yo R.r (Real.exp 1)).indicator (fun x => Real.log (R.r x)) ((A.chart j).symm y)) *
          locDens A Φ j y := mul_le_mul_of_nonneg_right key hd
    _ = _ := by ring
end GlobalTheory.CompanionTheory.Ar.Giv.Conv
