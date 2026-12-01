-- Prove2me | solution 1 for Panoptic.den_quitar_acierto
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:11:43.739179+00:00
-- url     : https://prove2.me/submissions/bd867a1e-a530-4260-981e-87da9fbae9fe

import Mathlib.Tactic
import Definitions.hex_43.hex_4f.Def_PanopticDuplicados
import Definitions.hex_42.hex_e8.Def_PanopticQuitar

set_option autoImplicit true
open Panoptic
namespace Panoptic
theorem _root_.solution (n fp m : ℕ) :
    den n fp (m + 1) = den (n + 1) fp m - 1 / 2 := by
  unfold den; push_cast; ring
end Panoptic
