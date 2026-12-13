-- Prove2me | solution 1 for ElliottHalberstam.sum_Ico_period
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:10:28.963359+00:00
-- url     : https://prove2.me/submissions/bdc57643-a3e2-4488-a89b-c07422d09844

import Mathlib

section
open Finset

namespace ElliottHalberstam

variable {q : ℕ} [NeZero q]

/-- A sum over a complete set of residues `0, …, q − 1` is a sum over `ZMod q`. -/
theorem sum_range_zmod {M : Type*} [AddCommMonoid M] (f : ZMod q → M) :
    ∑ n ∈ range q, f (n : ZMod q) = ∑ j : ZMod q, f j := by
  refine sum_nbij' (fun n ↦ (n : ZMod q)) ZMod.val (fun _ _ ↦ mem_univ _)
    (fun j _ ↦ mem_range.2 (ZMod.val_lt j)) (fun n hn ↦ ZMod.val_natCast_of_lt (mem_range.1 hn))
    (fun j _ ↦ ZMod.natCast_zmod_val j) (fun _ _ ↦ rfl)

end ElliottHalberstam
end

open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
theorem solution (f : ZMod q → ℂ) (N : ℕ) :
    ∑ n ∈ Ico N (N + q), f (n : ZMod q) = ∑ j : ZMod q, f j := by
  induction N with
  | zero => rw [zero_add, ← range_eq_Ico, sum_range_zmod]
  | succ N ih =>
    have hq : 0 < q := NeZero.pos q
    rw [← ih, show N + 1 + q = N + q + 1 by ring, sum_Ico_succ_top (by omega),
      sum_eq_sum_Ico_succ_bot (show N < N + q by omega)]
    have : ((N + q : ℕ) : ZMod q) = (N : ZMod q) := by simp
    rw [this, add_comm]
