-- Prove2me | solution 1 for RamanujanNested.deficit_growth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:24:25.211142+00:00
-- url     : https://prove2.me/submissions/37d5253e-d5d2-4ae7-a6f2-1378b2e57412

module
public import Definitions.hex_63.hex_99.Def_RamanujanNested_UnboundedChain
public import Mathlib
public import Definitions.hex_38.hex_00.Def_RamanujanNested_HerschfeldClosure
public import Theorems.hex_f3.hex_a1.Thm_RamanujanNested_deficit_nonneg
public import Theorems.hex_54.hex_43.Thm_RamanujanNested_deficit_le_ceiling
public import Theorems.hex_9c.hex_d3.Thm_RamanujanNested_deficit_recursion

set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology
namespace RamanujanNested
theorem _root_.solution {N : ℝ} (hN : 2 ≤ N) :
    deficit N * (N + 1) / (N - 1) ≤ deficit (N + 1) := by
  have hN1pos : (0 : ℝ) < N - 1 := by linarith
  have hceil : deficit N ≤ N - 1 := deficit_le_ceiling hN
  have hnn : 0 ≤ deficit N := deficit_nonneg hN
  rw [deficit_recursion hN, div_le_div_iff₀ hN1pos hN1pos]
  have h1 : N + 1 ≤ 2 * N - deficit N := by linarith
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hnn) hN1pos.le]
end RamanujanNested
