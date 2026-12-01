-- Prove2me | solution 1 for Panoptic.den_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:05:52.593947+00:00
-- url     : https://prove2.me/submissions/5d25c72a-1e5c-40a3-b9d8-de4313863437

import Mathlib.Tactic
import Definitions.hex_43.hex_4f.Def_PanopticDuplicados

set_option autoImplicit true
open Panoptic
namespace Panoptic
theorem _root_.solution (n fp fn : ℕ) : 0 ≤ den n fp fn := by
  unfold den
  positivity
end Panoptic
