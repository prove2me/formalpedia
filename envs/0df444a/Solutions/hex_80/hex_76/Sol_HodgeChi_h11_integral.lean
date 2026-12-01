-- Prove2me | solution 1 for HodgeChi.h11_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:10:51.734156+00:00
-- url     : https://prove2.me/submissions/27a868aa-ddbc-4fa5-9af9-0e9229cb6501

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib
section
namespace HodgeChi
private theorem h11_num_mod3 : ∀ x : ZMod 3, 2 * x ^ 3 - 6 * x ^ 2 + 7 * x = 0 := by decide
end HodgeChi
end

set_option autoImplicit true
open HodgeChi
namespace HodgeChi
theorem _root_.solution (d : Int) : (3 : Int) ∣ h11_num d := by
  have h3 : ((h11_num d : Int) : ZMod 3) = 0 := by
    unfold h11_num; push_cast; exact h11_num_mod3 (d : ZMod 3)
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (h11_num d) 3).mp h3
end HodgeChi
