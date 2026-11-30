-- Prove2me | solution 1 for RamanujanNested.one_le_pow_of_one_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T06:55:52.105455+00:00
-- url     : https://prove2.me/submissions/9bbbf165-b919-4115-a578-ce0c5f58d487

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Definitions.hex_5f.hex_11.Def_RamanujanNested_Monotone
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.NumberTheory.PrimeCounting
public import Definitions.hex_c4.hex_e1.Def_RamanujanNested_PrimeChain

set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology
namespace RamanujanNested
theorem _root_.solution {r : ℝ} (hr : 1 < r) : ∀ n : ℕ, (1 : ℝ) ≤ r ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ j ihj =>
      rw [pow_succ]
      have hstep := mul_le_mul_of_nonneg_right ihj (by linarith : (0 : ℝ) ≤ r)
      linarith [hstep]
end RamanujanNested
