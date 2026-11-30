-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.Conv.expand_on
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:20:14.214936+00:00
-- url     : https://prove2.me/submissions/3bc644b6-e21f-49ae-a24f-8e00ca91d5b6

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
import Theorems.hex_3a.hex_02.Thm_GlobalTheory_T_local_density_inclusion_exclusion
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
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
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) (Yo : Set X)
    (hYo : IsOpen Yo) (hnull : ∀ j, volume ((A.chart j).target ∩ (A.chart j).symm ⁻¹' Yoᶜ) = 0)
    (P : Fin e → LocPot X) (f : Fin e → X → ℝ) (Θ : LocPot X) (hP : ∀ i, IsPotential A (P i))
    (hΘ : IsPotential A Θ) (hf : ∀ i, A.SmoothOn Yo (f i)) (j : Fin A.n)
    (K : Set (Fin e → ℂ)) (hKm : MeasurableSet K) (hKt : K ⊆ (A.chart j).target)
    (w : (Fin e → ℂ) → ℝ)
    (hI : ∀ T : Finset (Fin e), IntegrableOn (fun y => w y * locDens A (fun i =>
      (if i ∈ T then P i else LocPot.ofFun 0) + LocPot.ofFun (if i ∈ T then f i else 0) + Θ) j y) K) :
    IntegrableOn (fun y => w y * locDens A (fun i => P i + LocPot.ofFun (f i)) j y) K ∧
      ∫ y in K, w y * locDens A (fun i => P i + LocPot.ofFun (f i)) j y =
        ∑ T : Finset (Fin e), (-1 : ℝ) ^ (e - T.card) * ∫ y in K, w y * locDens A (fun i =>
          (if i ∈ T then P i else LocPot.ofFun 0) + LocPot.ofFun (if i ∈ T then f i else 0) + Θ) j y := by
  have hae0 : ∀ᵐ y ∂(volume : Measure (Fin e → ℂ)), y ∈ (A.chart j).target →
      (A.chart j).symm y ∈ Yo := by
    rw [ae_iff]
    refine measure_mono_null ?_ (hnull j)
    intro y hy
    simp only [Set.mem_setOf_eq, Classical.not_imp] at hy
    exact ⟨hy.1, hy.2⟩
  have hae : (fun y => w y * locDens A (fun i => P i + LocPot.ofFun (f i)) j y) =ᵐ[volume.restrict K]
      fun y => ∑ T : Finset (Fin e), (-1 : ℝ) ^ (e - T.card) * (w y * locDens A (fun i =>
        (if i ∈ T then P i else LocPot.ofFun 0) + LocPot.ofFun (if i ∈ T then f i else 0) + Θ) j y) := by
    refine (ae_restrict_iff' hKm).2 ?_
    filter_upwards [hae0] with y hy hyK
    rw [GlobalTheory.T.local_density_inclusion_exclusion A Yo P f Θ hYo hP hΘ hf j y ⟨hKt hyK, hy (hKt hyK)⟩, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    ring
  have hint := fun T (_ : T ∈ (Finset.univ : Finset (Finset (Fin e)))) => (hI T).const_mul ((-1 : ℝ) ^ (e - T.card))
  refine ⟨(integrable_finset_sum _ hint).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_finset_sum _ hint]
  simp_rw [integral_const_mul]
end GlobalTheory.CompanionTheory.Ar.Giv.Conv
