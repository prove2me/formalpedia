-- Prove2me | solution 1 for GlobalTheory.TauPeriod.ex_add_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:17:42.933822+00:00
-- url     : https://prove2.me/submissions/47a2cff9-c08a-490e-b9ed-c127c6f4d436

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_5d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FourierCoeffUnitCubeTranslateOfEntirePeriodic
import Definitions.hex_86.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableExpNegL1Norm
import Theorems.hex_b4.hex_88.Thm_GlobalTheory_TauPeriod_ex_add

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
theorem _root_.solution {g : ℕ} (n : Fin g → ℤ) (z : Fin g → ℂ) (j : Fin g) :
    ex n (z + Pi.single j 1) = ex n z := by
  rw [ex_add]
  have : ex n (Pi.single j 1) = 1 := by
    have e : ∑ i, (n i : ℂ) * (Pi.single j (1 : ℂ) : Fin g → ℂ) i = (n j : ℂ) := by
      simp [Pi.single_apply]
    rw [ex, e, show 2 * π * I * (n j : ℂ) = (n j : ℂ) * (2 * π * I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I (n j)
  rw [this, mul_one]
end GlobalTheory.TauPeriod
