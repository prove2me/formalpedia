-- Prove2me | solution 1 for RamanujanNested.limitVal_eq_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:47:31.395653+00:00
-- url     : https://prove2.me/submissions/b01faad0-bfd1-421e-8ff1-623064b35200

module
public import Definitions.hex_63.hex_99.Def_RamanujanNested_UnboundedChain
public import Mathlib
public import Definitions.hex_38.hex_00.Def_RamanujanNested_HerschfeldClosure
public import Theorems.hex_a6.hex_49.Thm_RamanujanNested_limitVal_le
public import Theorems.hex_54.hex_43.Thm_RamanujanNested_deficit_le_ceiling
public import Theorems.hex_04.hex_9b.Thm_RamanujanNested_deficit_quadratic_lower

set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology
namespace RamanujanNested
theorem _root_.solution {N : ℝ} (hN : 2 ≤ N) : limitVal N = N := by
  by_contra hne
  have hlt : limitVal N < N := lt_of_le_of_ne (limitVal_le hN) hne
  have hδ0_pos : 0 < deficit N := by unfold deficit; linarith
  have hN0pos : (0 : ℝ) < N * (N - 1) := by nlinarith
  obtain ⟨j, hj⟩ := exists_nat_gt (N * (N - 1) / deficit N - N)
  have hjnn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hNj : (2 : ℝ) ≤ N + (j : ℝ) := by linarith
  have hNjm1_pos : (0 : ℝ) < N + (j : ℝ) - 1 := by linarith
  have hlow := deficit_quadratic_lower hN j
  have hceil := deficit_le_ceiling hNj
  have hprod : N * (N - 1) < (N + (j : ℝ)) * deficit N := by
    have h1 : N * (N - 1) / deficit N < N + (j : ℝ) := by linarith
    rwa [div_lt_iff₀ hδ0_pos] at h1
  have hfinal : N + (j : ℝ) - 1 <
      deficit N * ((N + (j : ℝ)) * (N + (j : ℝ) - 1)) / (N * (N - 1)) := by
    rw [lt_div_iff₀ hN0pos]
    nlinarith [mul_lt_mul_of_pos_right hprod hNjm1_pos]
  linarith [hlow, hceil, hfinal]
end RamanujanNested
