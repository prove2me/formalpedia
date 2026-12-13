-- Prove2me | solution 1 for ElliottHalberstam.sum_stdAddChar_indicator
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:10:29.194589+00:00
-- url     : https://prove2.me/submissions/635d8275-4efd-45aa-a006-33c9a9a8028e

import Mathlib
import Definitions.hex_b0.hex_db.Def_EH_Decoupling

section
open Finset

namespace ElliottHalberstam

section zmod

variable {q : ℕ} [NeZero q]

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
variable {P : ℕ} [NeZero P]
theorem solution {k K : ℕ} (hk : k < P) (hK : K < P) :
    ∑ t : ZMod P, (∑ j ∈ range (K + 1), ZMod.stdAddChar (-(t * (j : ZMod P)))) *
        ZMod.stdAddChar (t * (k : ZMod P)) = if k ≤ K then (P : ℂ) else 0 := by
  simp_rw [sum_mul]
  rw [sum_comm]
  have h1 : ∀ j ∈ range (K + 1), ∑ t : ZMod P, ZMod.stdAddChar (-(t * (j : ZMod P))) *
      ZMod.stdAddChar (t * (k : ZMod P)) = if k = j then (P : ℂ) else 0 := by
    intro j hj
    have hj' : j < P := by have := mem_range.1 hj; omega
    have h2 : ∀ t : ZMod P, ZMod.stdAddChar (-(t * (j : ZMod P))) *
        ZMod.stdAddChar (t * (k : ZMod P)) =
          ZMod.stdAddChar (((k : ZMod P) - (j : ZMod P)) * t) := fun t ↦ by
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    simp_rw [h2]
    rw [sum_stdAddChar_mul]
    have h3 : ((k : ZMod P) - (j : ZMod P) = 0) ↔ k = j := by
      rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff']
      rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hj']
    simp only [h3]
  rw [sum_congr rfl h1, sum_ite_eq]
  simp only [mem_range, Nat.lt_succ_iff]
