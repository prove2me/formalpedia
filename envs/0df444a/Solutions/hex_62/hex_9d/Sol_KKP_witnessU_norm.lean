-- Prove2me | solution 1 for KKP.witnessU_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:52:06.959159+00:00
-- url     : https://prove2.me/submissions/1cbc14da-196e-45d8-9292-31309e063f78

module
public import Mathlib
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Definitions.hex_54.hex_99.Def_KKP_Bridge

set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix
namespace KKP
theorem _root_.solution (s : ℕ) : witnessU s ⬝ᵥ witnessU s = 3 * (s : ℝ) := by
  simp [dotProduct, Fintype.sum_sum_type, witnessU, Fintype.card_prod]
end KKP
