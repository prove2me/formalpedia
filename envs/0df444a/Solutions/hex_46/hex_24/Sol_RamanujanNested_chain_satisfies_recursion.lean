-- Prove2me | solution 1 for RamanujanNested.chain_satisfies_recursion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:01:14.220223+00:00
-- url     : https://prove2.me/submissions/25f68f08-52c9-4665-9311-a18b092ccee7

module
public import Definitions.hex_20.hex_47.Def_RamanujanNested_Defs
public import Definitions.hex_bc.hex_ff.Def_RamanujanNested_IdentityChain

set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution (N k : ℕ) (hN : 2 ≤ N) :
    chainClosedForm N k =
      Real.sqrt (1 + ((N : ℝ) + (k : ℝ) - 2) * chainClosedForm N (k + 1)) := by
  have hNR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hpos : (0 : ℝ) ≤ (N : ℝ) + (k : ℝ) - 1 := by linarith
  have hsucc : chainClosedForm N (k + 1) = (N : ℝ) + (k : ℝ) := by
    unfold chainClosedForm; push_cast; ring
  rw [hsucc]
  have hcore : 1 + ((N : ℝ) + (k : ℝ) - 2) * ((N : ℝ) + (k : ℝ)) =
      ((N : ℝ) + (k : ℝ) - 1) ^ 2 := by ring
  unfold chainClosedForm
  rw [hcore]
  exact (Real.sqrt_sq hpos).symm
end RamanujanNested
