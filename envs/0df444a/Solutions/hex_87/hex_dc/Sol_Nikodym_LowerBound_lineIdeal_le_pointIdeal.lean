-- Prove2me | solution 1 for Nikodym.LowerBound.lineIdeal_le_pointIdeal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:26:53.140627+00:00
-- url     : https://prove2.me/submissions/5d28d897-4374-445e-b9d6-81b4b6e23e0b

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Theorems.hex_fb.hex_eb.Thm_Nikodym_LowerBound_mem_lineIdeal
import Theorems.hex_4f.hex_e5.Thm_Nikodym_LowerBound_lineRes_eval

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)
namespace Nikodym.LowerBound
theorem _root_.solution (a : K) : lineIdeal b v ≤ pointIdeal (b + a • v) := by
  intro f hf
  rw [mem_pointIdeal, ← lineRes_eval, mem_lineIdeal.mp hf, Polynomial.eval_zero]
end Nikodym.LowerBound
