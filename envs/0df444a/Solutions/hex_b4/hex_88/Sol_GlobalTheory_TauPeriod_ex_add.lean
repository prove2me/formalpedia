-- Prove2me | solution 1 for GlobalTheory.TauPeriod.ex_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:36:05.960805+00:00
-- url     : https://prove2.me/submissions/2239971a-d6d1-4e86-bc70-4062f9b2e114

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_5d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FourierCoeffUnitCubeTranslateOfEntirePeriodic
import Definitions.hex_86.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableExpNegL1Norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Complex
open scoped Real
noncomputable section
open GlobalTheory GlobalTheory.TauPeriod
namespace GlobalTheory.TauPeriod
theorem _root_.solution {g : ℕ} (n : Fin g → ℤ) (z w : Fin g → ℂ) : ex n (z + w) = ex n z * ex n w := by
  simp only [ex, ← Complex.exp_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
end GlobalTheory.TauPeriod
