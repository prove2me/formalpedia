-- Prove2me | solution 1 for Nikodym.LowerBound.le_mul_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:47:59.13451+00:00
-- url     : https://prove2.me/submissions/1e4dcc2a-d482-4710-9e9a-03d054924599

import Mathlib
import Definitions.hex_33.hex_63.Def_Nikodym_LowerBound_Arithmetic_Multiplicity

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
namespace Nikodym.LowerBound
theorem _root_.solution (a M L : ℕ) (hLM : L ≤ M) :
    a * M + L ≤ (a + 1) * M := by
  rw [add_one_mul]
  exact Nat.add_le_add_left hLM _
end Nikodym.LowerBound
