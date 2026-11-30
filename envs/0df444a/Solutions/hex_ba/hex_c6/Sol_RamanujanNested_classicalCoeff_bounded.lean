-- Prove2me | solution 1 for RamanujanNested.classicalCoeff_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:57:21.538747+00:00
-- url     : https://prove2.me/submissions/0876662a-5867-4e2b-9a6e-cab2578f5c14

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Definitions.hex_5f.hex_11.Def_RamanujanNested_Monotone
public import Definitions.hex_bc.hex_ff.Def_RamanujanNested_IdentityChain
public import Mathlib
public import Definitions.hex_63.hex_99.Def_RamanujanNested_UnboundedChain
public import Theorems.hex_c2.hex_fd.Thm_RamanujanNested_rollUp_classicalCoeff_bounded

set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution {N : ℝ} (hN : 1 ≤ N) (d : ℕ) :
    0 ≤ truncRadical (classicalCoeff N) d ∧ truncRadical (classicalCoeff N) d ≤ N :=
  rollUp_classicalCoeff_bounded d N 1 hN (by norm_num) hN
end RamanujanNested
