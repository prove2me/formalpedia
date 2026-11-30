-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.log_mul_eP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:44:23.146963+00:00
-- url     : https://prove2.me/submissions/69de3a1a-5974-4b61-b78b-6d822738b159

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution {C : ℝ} {l : ℕ} (hl : 2 ≤ l) :
    Real.log l * eP L C l = C * (Real.log l + hB L * (Real.log l / l) + Real.log (hB L)) := by
  unfold eP Real.logb
  have : 0 < Real.log (l : ℝ) := Real.log_pos (by exact_mod_cast hl)
  field_simp
end Formalism.MainNotions.TwistedPlaces
