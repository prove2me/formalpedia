-- Prove2me | solution 1 for QuarterSumLadder.weight_two_trichotomy_valuation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:06:21.998025+00:00
-- url     : https://prove2.me/submissions/3947a188-91fe-4848-bc88-a8d123eacf96

module
public import Definitions.hex_c5.hex_c6.Def_QuarterSumLadder
public import Definitions.hex_53.hex_13.Def_QuarterSumLadder_Solution
public import Theorems.hex_42.hex_3c.Thm_QuarterSumLadder_vlam_B2


set_option autoImplicit true
@[expose] public section
public section
open QuarterSumLadder
open Finset
variable {p : ℕ} [hp : Fact p.Prime]
namespace QuarterSumLadder
theorem _root_.solution {χ : MulChar (ZMod p) GaussianInt} (hp8 : p % 8 = 1) (hχ : orderOf χ = 4) :
    (χ 2 = -1 → vlam (B2 χ) = 5) ∧ (χ 2 = 1 → p % 16 = 9 → vlam (B2 χ) = 6) ∧
      (χ 2 = 1 → p % 16 = 1 → B2 χ ≠ 0 → 7 ≤ vlam (B2 χ)) :=
  vlam_B2 hp8 hχ
end QuarterSumLadder
