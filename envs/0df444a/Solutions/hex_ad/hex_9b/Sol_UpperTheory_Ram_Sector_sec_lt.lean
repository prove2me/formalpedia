-- Prove2me | solution 1 for UpperTheory.Ram.Sector.sec_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:30:32.344029+00:00
-- url     : https://prove2.me/submissions/2e4cf07c-a2ee-4b94-8a77-ea4a3c6d5d5c

import Mathlib
import Definitions.hex_30.hex_14.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_Sector

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex
open UpperTheory UpperTheory.Ram UpperTheory.Ram.Sector
namespace UpperTheory.Ram.Sector
theorem _root_.solution {w : ℕ} (hw : 0 < w) (z : ℂ) : sec w z < w := by
  unfold sec
  have hp := Real.pi_pos
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  rw [Nat.floor_lt' hw.ne', div_lt_iff₀ (by positivity)]
  have := arg_le_pi z
  nlinarith
end UpperTheory.Ram.Sector
