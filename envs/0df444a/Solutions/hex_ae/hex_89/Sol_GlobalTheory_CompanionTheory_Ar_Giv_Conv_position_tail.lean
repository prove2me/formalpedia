-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.Conv.position_tail
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:42:08.576406+00:00
-- url     : https://prove2.me/submissions/2c3206ad-e76e-4ae3-88fb-9366441958c9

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
import Theorems.hex_82.hex_d5.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Giv_Conv_tailLogBound_congr___24e0673db47b
import Theorems.hex_ab.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_Giv_Conv_isPsh_reassoc
import Theorems.hex_d1.hex_cd.Thm_GlobalTheory_T_mixed_energy_uniform_bound
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_23.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_isPsh_of_isPosPot_186652998a19
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_f3.hex_9d.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_isPsh_of_isPosPot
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
theorem _root_.solution (e : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : FinHolAtlas e X) (R : GroundTheory.Heights₂.Heights.Regular.RegChartData A) (Θ : LocPot X)
    (hΘ : IsPotential A Θ) (hΘp : IsPosPot A Θ) (P : Fin e → LocPot X) (C : ℝ)
    (hP : ∀ i, IsPotential A (P i)) (T : Finset (Fin e)) :
    ∃ CE : ℝ, ∀ u : Fin e → X → ℝ, (∀ i, A.Smooth (u i)) →
      (∀ i, IsPsh A (P i + LocPot.ofFun (u i) + Θ)) →
      (∀ i, ∀ x ∈ R.Yo, |u i x| ≤ C + C * Real.log (R.r x) ∧ u i x ≤ C) →
      (∀ i, IsPsh A ((if i ∈ T then P i else LocPot.ofFun 0) +
        LocPot.ofFun (if i ∈ T then u i else 0) + Θ)) ∧
      TailLogBound A R.Yo R.r (fun i => (if i ∈ T then P i else LocPot.ofFun 0) +
        LocPot.ofFun (if i ∈ T then u i else 0) + Θ) CE := by
  have hz : A.Smooth (0 : X → ℝ) := fun j => contDiffOn_const
  have hth : ∀ i, IsPotential A ((if i ∈ T then P i else LocPot.ofFun 0) + Θ) := by
    intro i
    refine isPotentialAdd A _ _ ?_ hΘ
    split_ifs
    · exact hP i
    · exact isPotential_ofFun A _ hz
  obtain ⟨CE, hCE⟩ := GlobalTheory.T.mixed_energy_uniform_bound e X A R Θ hΘ hΘp
    (fun i => (if i ∈ T then P i else LocPot.ofFun 0) + Θ) |C| hth
  refine ⟨CE, fun u hu hpsh hb => ?_⟩
  have h1 : ∀ i, IsPsh A ((if i ∈ T then P i else LocPot.ofFun 0) +
      LocPot.ofFun (if i ∈ T then u i else 0) + Θ) := by
    intro i
    by_cases hi : i ∈ T
    · simp only [hi, if_true]
      exact hpsh i
    · simp only [hi, if_false]
      intro x j y hy w
      have h3 := ReciprocityTheory.AnForm.P.TailBoundAlt.isPsh_of_isPosPot A Θ hΘp x j y ⟨hy.1, hy.2.2⟩ w
      have h2 : (LocPot.ofFun (0 : X → ℝ) + LocPot.ofFun 0 + Θ).φ x = Θ.φ x := by
        funext z
        change (0 : ℝ) + 0 + Θ.φ x z = Θ.φ x z
        ring
      rw [h2]
      exact h3
  refine ⟨h1, ?_⟩
  have hlog : ∀ x ∈ R.Yo, 0 ≤ Real.log (R.r x) := fun x hx => Real.log_nonneg (R.one_le_r x hx)
  have h4 := hCE (fun i => if i ∈ T then u i else 0) ?_ (fun i => isPsh_reassoc A _ _ _ (h1 i)) ?_ ?_
  · refine tailLogBound_congr_φ A _ _ (fun i => ?_) CE h4
    funext x z
    change _ + Θ.φ x z + _ = _ + _ + Θ.φ x z
    ring
  · intro i
    split_ifs
    · exact hu i
    · exact hz
  · intro i x hx
    have hC : C + C * Real.log (R.r x) ≤ |C| + |C| * Real.log (R.r x) :=
      add_le_add (le_abs_self C) (mul_le_mul_of_nonneg_right (le_abs_self C) (hlog x hx))
    split_ifs
    · exact (hb i x hx).1.trans hC
    · simp only [Pi.zero_apply, abs_zero]
      have hz0 : 0 ≤ |C| + |C| * Real.log (R.r x) :=
        add_nonneg (abs_nonneg C) (mul_nonneg (abs_nonneg C) (hlog x hx))
      exact hz0
  · intro i x hx
    split_ifs
    · exact (hb i x hx).2.trans (le_abs_self C)
    · simp [abs_nonneg]
end GlobalTheory.CompanionTheory.Ar.Giv.Conv
