-- Prove2me | solution 1 for GlobalTheory.TauPeriod.norm_ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:35:06.573666+00:00
-- url     : https://prove2.me/submissions/ddd33f39-3395-4818-a105-9417e9251005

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
theorem _root_.solution {g : ℕ} (n : Fin g → ℤ) (z : Fin g → ℂ) :
    ‖ex n z‖ = Real.exp (-(2 * π) * ∑ i, (n i : ℝ) * (z i).im) := by
  rw [ex, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Finset.mul_sum, Complex.re_sum]
end GlobalTheory.TauPeriod
