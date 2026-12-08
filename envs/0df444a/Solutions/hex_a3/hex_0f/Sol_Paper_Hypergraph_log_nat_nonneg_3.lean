-- Prove2me | solution 3 for Paper.Hypergraph.log_nat_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:39:29.010657+00:00
-- url     : https://prove2.me/submissions/8891be8f-ce77-420b-923d-570579ef46c8

import Definitions.hex_a6.hex_dc.Def_Paper_RoundingSeparation
import Definitions.hex_60.hex_07.Def_Paper_TwoTerminalRounding
set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Finset
attribute [local instance] Classical.propDecidable
open Paper Paper.Hypergraph
theorem solution (n : ℕ) : 0 ≤ Real.log (n : ℝ) := by
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
