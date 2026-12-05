-- Prove2me | solution 1 for PositivityTheory.RL.Fock.cis_temperate
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:08:45.850504+00:00
-- url     : https://prove2.me/submissions/2dd946e1-64e5-4c6b-87f8-feb73be262fe

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_ed.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBoundPolyMulExp
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Theorems.hex_14.hex_05.Thm_PositivityTheory_RL_Fock_cos_temperate
import Theorems.hex_c4.hex_3f.Thm_PositivityTheory_RL_Fock_sin_temperate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped SchwartzMap LineDeriv
open MeasureTheory Complex
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Fock
open scoped Nat
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem solution : Function.HasTemperateGrowth (fun t : ℝ => cexp (I * t)) := by
  have e : (fun t : ℝ => cexp (I * t)) = (ofReal ∘ Real.cos) + (ofReal ∘ Real.sin) * fun _ => I := by
    funext t
    simp [mul_comm I, exp_mul_I]
  rw [e]
  exact (Function.Complex.hasTemperateGrowth_ofReal.comp cos_temperate).add
    ((Function.Complex.hasTemperateGrowth_ofReal.comp sin_temperate).mul (Function.HasTemperateGrowth.const I))
