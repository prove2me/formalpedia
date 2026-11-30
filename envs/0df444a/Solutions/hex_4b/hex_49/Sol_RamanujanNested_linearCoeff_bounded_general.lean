-- Prove2me | solution 1 for RamanujanNested.linearCoeff_bounded_general
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:57:54.352877+00:00
-- url     : https://prove2.me/submissions/322a3073-a2a0-4924-a081-02cc506831b0

module
public import Definitions.hex_07.hex_3c.Def_RamanujanNested_LinearChain
public import Mathlib
public import Definitions.hex_b9.hex_62.Def_RamanujanNested_LinearChainGeneral
public import Theorems.hex_48.hex_10.Thm_RamanujanNested_rollUp_linearCoeff_bounded_general

set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution {m N : ℝ} (hm : 0 < m) (hN : 2 * m ≤ N) (d : ℕ) :
    0 ≤ truncRadical (linearCoeff m N) d ∧ truncRadical (linearCoeff m N) d ≤ N + 1 :=
  rollUp_linearCoeff_bounded_general d m N 1 hm hN (by norm_num) (by linarith)
end RamanujanNested
