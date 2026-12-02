-- Prove2me | solution 1 for TuranStability.CliqueCounting.countingStatement_of_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T10:46:53.311208+00:00
-- url     : https://prove2.me/submissions/bd7369c4-4125-4faf-9e86-3457b28bf33e

module
public import Mathlib
public import Definitions.hex_92.hex_87.Def_TuranStability_CliqueCounting

set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open CliqueCounting
variable {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]
namespace CliqueCounting
theorem _root_.solution {r : ℕ} (hr : r ≤ 1) : CountingStatement G r := by
  intro s η d _ _ _ _ _
  have hsub : ∀ i j : Fin r, i = j := fun i j => by ext; omega
  rw [filter_true_of_mem fun x _ i j hij => absurd (hsub i j) hij, card_piFinset,
    Nat.choose_eq_zero_of_lt (by omega)]
  push_cast
  have hP : (0 : ℝ) ≤ ∏ i, (#(s i) : ℝ) := by positivity
  have : (1 : ℝ) / 2 ^ r ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  rw [pow_zero]
  nlinarith
end CliqueCounting
