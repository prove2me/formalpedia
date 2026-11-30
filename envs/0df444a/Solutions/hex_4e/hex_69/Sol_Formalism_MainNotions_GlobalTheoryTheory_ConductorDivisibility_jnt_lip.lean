-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.ConductorDivisibility.jnt_lip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:52:20.60912+00:00
-- url     : https://prove2.me/submissions/51688352-baf3-4492-b168-f7e6ed779540

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_8a.hex_2d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LocalCountingBounds
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_99.hex_61.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_RamDiscr
import Definitions.hex_83.hex_4f.Def_Development_AutomorphicArithmetic_ConductorsKronecker_dataField
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_07.hex_42.Thm_UpperTheory_GL_dataField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions
open scoped Pointwise
open Formalism.MainNotions.GlobalTheoryTheory.ConductorDivisibility
open MeasureTheory Set Filter Topology
namespace Formalism.MainNotions.GlobalTheoryTheory.ConductorDivisibility
theorem _root_.solution {f : ℝ → ℂ} {a b B : ℝ} (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, (∀ n : ℕ, x ≠ n) → DifferentiableAt ℝ f x)
    (hB : ∀ x ∈ Icc a b, ‖deriv f x‖ ≤ B) : ‖f b - f a‖ ≤ B * (b - a) := by
  have hs : (Set.range (fun n : ℕ => (n : ℝ))).Countable := Set.countable_range _
  have Hd : ∀ x ∈ Ioo a b \ Set.range (fun n : ℕ => (n : ℝ)), HasDerivAt f (deriv f x) x := by
    intro x hx
    exact (hd x hx.1 (fun n hn => hx.2 ⟨n, hn.symm⟩)).hasDerivAt
  have Hi : IntervalIntegrable (deriv f) volume a b := by
    refine IntervalIntegrable.mono_fun'
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => B) volume a b)
      (measurable_deriv f).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
    rw [uIoc_of_le hab] at hx
    exact hB x (Ioc_subset_Icc_self hx)
  rw [← integral_eq_of_hasDerivAt_off_countable_of_le f (deriv f) hab hs hc Hd Hi]
  calc ‖∫ x in a..b, deriv f x‖ ≤ B * |b - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const
          (fun x hx => hB x (Ioc_subset_Icc_self (by rwa [uIoc_of_le hab] at hx)))
    _ = B * (b - a) := by rw [abs_of_nonneg (by linarith)]
end Formalism.MainNotions.GlobalTheoryTheory.ConductorDivisibility
