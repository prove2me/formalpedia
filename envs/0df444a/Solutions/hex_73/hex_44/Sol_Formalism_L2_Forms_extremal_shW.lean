-- Prove2me | solution 1 for Formalism.L2.Forms.extremal_shW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T09:06:44.915418+00:00
-- url     : https://prove2.me/submissions/848dfebb-33f8-43be-a955-75f56984756b

import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_5d.hex_e0.Def_Formalism_LocalToGlobal_HermitianForms_DetShiftShW
import Theorems.hex_de.hex_e0.Thm_Formalism_L2_Forms_natW_shW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions
variable {N : ℕ}
namespace Formalism.L2.Forms
theorem _root_.solution (R : Type) [CommRing R] (l : DomWeight N) (c : ℤ) : extremal R N (shW l c) = extremal R N l := by
  unfold extremal
  rw [natW_shW]
end Formalism.L2.Forms
