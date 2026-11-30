-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.ConductorDivisibility.jnt_c_int_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:30:35.746933+00:00
-- url     : https://prove2.me/submissions/2c99747d-f201-4bbc-9381-ce7a317649fb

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
import Theorems.hex_76.hex_03.Thm_Formalism_MainNotions_GlobalTheoryTheory_ConductorDivisibility_jnt_lip_sum
import Theorems.hex_ca.hex_5d.Thm_Formalism_MainNotions_GlobalTheoryTheory_ConductorDivisibility_gChi_eq_of_ne_one
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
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
theorem _root_.solution {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (C : ℝ)
    (hc : ∀ y : ℝ, 1 ≤ y → ‖deriv (fun t : ℝ => gChi χ t) y‖ ≤ Real.log y + C + ‖logDerivativeAtOne χ‖)
    (y₁ y₂ : ℝ) (h1 : 1 ≤ y₁) (h12 : y₁ ≤ y₂) :
    ‖gChi χ y₂ - gChi χ y₁‖ ≤ (Real.log y₂ + C + ‖logDerivativeAtOne χ‖) * (y₂ - y₁) := by
  have hg := gChi_eq_of_ne_one χ hχ
  have hdl : ∀ x : ℝ, DifferentiableAt ℝ (fun t : ℝ => (t : ℂ) * logDerivativeAtOne χ) x :=
    fun x => ((hasDerivAt_id' x).ofReal_comp.mul_const (logDerivativeAtOne χ)).differentiableAt
  have key := jnt_lip_sum χ (fun t : ℝ => (t : ℂ) * logDerivativeAtOne χ) (B := Real.log y₂ + C + ‖logDerivativeAtOne χ‖) h12
    (fun x _ => (hdl x).continuousAt.continuousWithinAt) (fun x _ => hdl x)
    (fun x hx => by
      have hx1 := hc x (h1.trans hx.1)
      rw [hg] at hx1
      refine hx1.trans ?_
      have hlog : Real.log x ≤ Real.log y₂ := Real.log_le_log (by linarith [hx.1]) hx.2
      linarith)
  have e1 : gChi χ y₂ = sumLamChi χ y₂ + (y₂ : ℂ) * logDerivativeAtOne χ := congrFun hg y₂
  have e2 : gChi χ y₁ = sumLamChi χ y₁ + (y₁ : ℂ) * logDerivativeAtOne χ := congrFun hg y₁
  rw [e1, e2]
  exact key
end Formalism.MainNotions.GlobalTheoryTheory.ConductorDivisibility
