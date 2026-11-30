-- Prove2me | solution 1 for N4Code.rowPermute_col0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T10:14:24.173898+00:00
-- url     : https://prove2.me/submissions/3dc380e5-f92f-4c63-9e95-158762869279

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn

set_option autoImplicit true
open scoped BigOperators
noncomputable section
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution (ρ : Equiv (Fin 4) (Fin 4)) : rowPermute ρ col0 = col0 := by
  funext k
  simp [rowPermute, col0]
end N4Code
