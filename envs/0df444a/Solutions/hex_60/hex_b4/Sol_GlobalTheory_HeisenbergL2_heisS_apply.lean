-- Prove2me | solution 1 for GlobalTheory.HeisenbergL2.heisS_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:09:16.419707+00:00
-- url     : https://prove2.me/submissions/b364e7ee-ffee-4206-aed0-87af6ad79cee

import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_6f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSeminormTranslateSubLineDerivLe
import Definitions.hex_fd.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSeminormLinearPhaseSecondOrderLe
import Definitions.hex_4c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzSeminormSmulLeftLinearPhaseLe
import Definitions.hex_80.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergEquivariantIsometry
import Theorems.hex_2b.hex_d6.Thm_GlobalTheory_LinPhaseSeminorm_hasTemperateGrowth_phase
import Theorems.hex_0d.hex_4a.Thm_GlobalTheory_LinPhaseSeminorm_phase_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped SchwartzMap
noncomputable section
open GlobalTheory GlobalTheory.HeisenbergL2
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace GlobalTheory.HeisenbergL2
theorem _root_.solution (a : V) (L : V →L[ℝ] ℝ) (c t : ℝ) (f : 𝓢(V, ℂ)) (x : V) :
    heisS a L c t f x =
      Complex.exp (-(2 * Real.pi * Complex.I) * ((t * L x + t ^ 2 * c : ℝ) : ℂ)) * f (x + t • a) := by
  rw [heisS, SchwartzMap.smulLeftCLM_apply_apply (by
      rw [GlobalTheory.LinPhaseSeminorm.phase_eq]; exact GlobalTheory.LinPhaseSeminorm.hasTemperateGrowth_phase L c t),
    SchwartzMap.compSubConstCLM_apply, smul_eq_mul, sub_neg_eq_add]
end GlobalTheory.HeisenbergL2
