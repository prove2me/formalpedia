-- Prove2me | solution 2 for Formalism.L2.Forms.half_gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:53:29.94017+00:00
-- url     : https://prove2.me/submissions/87be2ede-a503-4cbc-9a5f-223d3e2dda10

import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_70.hex_30.Def_Formalism_LocalToGlobal_HermitianForms_Interlace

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
namespace Formalism.L2.Forms
theorem _root_.solution (a b : ℚ) (ha : ∃ z : ℤ, a = z + 1 / 2) (hb : ∃ z : ℤ, b = z) (hab : b < a) : b + 1 / 2 ≤ a := by
  obtain ⟨z, rfl⟩ := ha
  obtain ⟨z', rfl⟩ := hb
  have : z' ≤ z := by
    by_contra hc
    have h1 : z + 1 ≤ z' := by omega
    have h2 : ((z : ℚ) + 1) ≤ z' := by exact_mod_cast h1
    linarith
  have h2 : (z' : ℚ) ≤ z := by exact_mod_cast this
  linarith
end Formalism.L2.Forms
