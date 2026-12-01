-- Prove2me | solution 1 for HodgeChi.chi3_par
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:05:29.832728+00:00
-- url     : https://prove2.me/submissions/df1b7109-55a9-49b5-83c2-bcb42e7ad2d7

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib

set_option autoImplicit true
open HodgeChi
namespace HodgeChi
theorem _root_.solution (d : Int) : Even (chi3 d) := by
  rcases Int.even_or_odd d with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨-8 * k ^ 4 + 20 * k ^ 3 - 20 * k ^ 2 + 10 * k, by subst hk; unfold chi3; ring⟩
  · exact ⟨-8 * k ^ 4 + 4 * k ^ 3 - 2 * k ^ 2 + k + 2, by subst hk; unfold chi3; ring⟩
end HodgeChi
