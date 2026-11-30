-- Prove2me | solution 1 for RamanujanNested.deficit_recursion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:14:00.797476+00:00
-- url     : https://prove2.me/submissions/8e33e0f4-3bf0-4530-b883-95c410d43858

module
public import Definitions.hex_63.hex_99.Def_RamanujanNested_UnboundedChain
public import Mathlib
public import Definitions.hex_38.hex_00.Def_RamanujanNested_HerschfeldClosure
public import Theorems.hex_96.hex_b1.Thm_RamanujanNested_limitVal_ge_one
public import Theorems.hex_48.hex_e3.Thm_RamanujanNested_limitVal_functional_eq

set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology
namespace RamanujanNested
theorem _root_.solution {N : ℝ} (hN : 2 ≤ N) :
    deficit (N + 1) = deficit N * (2 * N - deficit N) / (N - 1) := by
  have hFE := limitVal_functional_eq hN
  have hN1pos : (0 : ℝ) < N - 1 := by linarith
  have hL1_nonneg : (0 : ℝ) ≤ 1 + (N - 1) * limitVal (N + 1) := by
    have := limitVal_ge_one (show (2 : ℝ) ≤ N + 1 by linarith)
    nlinarith
  have hsq : (limitVal N) ^ 2 = 1 + (N - 1) * limitVal (N + 1) := by
    rw [hFE]; exact Real.sq_sqrt hL1_nonneg
  unfold deficit
  rw [eq_div_iff (ne_of_gt hN1pos)]
  linear_combination hsq
end RamanujanNested
