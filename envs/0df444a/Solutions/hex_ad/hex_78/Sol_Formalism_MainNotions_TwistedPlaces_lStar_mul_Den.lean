-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.lStar_mul_Den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:25:15.184881+00:00
-- url     : https://prove2.me/submissions/c64779ba-2182-4784-bde5-1ff758d3c66f

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_68.hex_2c.Thm_Formalism_MainNotions_TwistedPlaces_Den_pos
import Theorems.hex_0e.hex_c1.Thm_Formalism_MainNotions_TwistedPlaces_lStar_eq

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
theorem _root_.solution : lStar L * Den L = D.R.m * L.sc.b := by
  have hD := (Den_pos L).ne'
  rw [lStar_eq]
  field_simp
end Formalism.MainNotions.TwistedPlaces
