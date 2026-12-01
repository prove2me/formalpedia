-- Prove2me | solution 1 for HodgeChi.fano_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:10:01.829481+00:00
-- url     : https://prove2.me/submissions/82a27991-89f9-4f03-85b3-a971d78de444

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib

set_option autoImplicit true
open HodgeChi
namespace HodgeChi
theorem _root_.solution (m n : ℕ) : pg m n = 0 ↔ m < n + 1 := by
  unfold pg; exact Nat.choose_eq_zero_iff
end HodgeChi
