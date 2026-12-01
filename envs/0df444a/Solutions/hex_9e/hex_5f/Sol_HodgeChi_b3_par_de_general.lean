-- Prove2me | solution 1 for HodgeChi.b3_par_de_general
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:10:50.629557+00:00
-- url     : https://prove2.me/submissions/4bb555bc-c79e-4d8d-be9d-19c9deb3f69e

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib
import Theorems.hex_a5.hex_15.Thm_HodgeChi_chiN_par

set_option autoImplicit true
open HodgeChi
namespace HodgeChi
theorem _root_.solution (d : Int) : (2 : Int) ∣ (4 - chiN 3 d) := by
  obtain ⟨r, hr⟩ := chiN_par 3 ⟨1, rfl⟩ d
  exact ⟨2 - r, by omega⟩
end HodgeChi
