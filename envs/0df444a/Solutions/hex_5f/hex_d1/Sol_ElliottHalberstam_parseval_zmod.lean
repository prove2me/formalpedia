-- Prove2me | solution 1 for ElliottHalberstam.parseval_zmod
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:10:28.81303+00:00
-- url     : https://prove2.me/submissions/2785d452-7fc5-4199-bffb-ae5064490906

import Mathlib
import Definitions.hex_fc.hex_10.Def_EH_LargeSieveCharacters

section
open Finset

namespace ElliottHalberstam

section zmod

variable {q : ℕ} [NeZero q]

theorem norm_stdAddChar (x : ZMod q) : ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _

theorem conj_stdAddChar (x : ZMod q) :
    (starRingEnd ℂ) (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [← Complex.inv_eq_conj (norm_stdAddChar x), AddChar.map_neg_eq_inv]

theorem sum_stdAddChar_mul (t : ZMod q) :
    ∑ i : ZMod q, ZMod.stdAddChar (t * i) = if t = 0 then (q : ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar q h)

end zmod

end ElliottHalberstam
end

open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
theorem solution (Φ : ZMod q → ℂ) :
    ∑ k : ZMod q, ‖∑ j : ZMod q, ZMod.stdAddChar (-(j * k)) * Φ j‖ ^ 2 =
      q * ∑ j : ZMod q, ‖Φ j‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, map_mul, conj_stdAddChar, sum_mul_sum]
  calc ∑ k : ZMod q, ∑ j : ZMod q, ∑ j' : ZMod q,
        ZMod.stdAddChar (-(j * k)) * Φ j *
          (ZMod.stdAddChar (-(-(j' * k))) * (starRingEnd ℂ) (Φ j'))
      = ∑ j : ZMod q, ∑ j' : ZMod q, Φ j * (starRingEnd ℂ) (Φ j') *
          ∑ k : ZMod q, ZMod.stdAddChar ((j' - j) * k) := by
        rw [sum_comm]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [sum_comm]
        refine sum_congr rfl fun j' _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun k _ ↦ ?_
        have : ZMod.stdAddChar ((j' - j) * k) =
            ZMod.stdAddChar (-(j * k)) * ZMod.stdAddChar (-(-(j' * k))) := by
          rw [← AddChar.map_add_eq_mul]; congr 1; ring
        rw [this]; ring
    _ = ∑ j : ZMod q, Φ j * (starRingEnd ℂ) (Φ j) * q := by
        refine sum_congr rfl fun j _ ↦ ?_
        simp_rw [sum_stdAddChar_mul]
        rw [sum_eq_single j (fun j' _ hne ↦ by simp [sub_eq_zero, hne]) (by simp)]
        simp
    _ = (q : ℂ) * ∑ j : ZMod q, Φ j * (starRingEnd ℂ) (Φ j) := by
        rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
