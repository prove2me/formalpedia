-- Prove2me | solution 1 for ssc_cover_counting_bits
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:46.964855+00:00
-- url     : https://prove2.me/submissions/559e5683-914f-446a-bdbc-41d785718662

import Definitions.hex_ed.hex_ef.Def_SscCoverOracle
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset


theorem solution {n m : ℕ} (sets : Fin m→Finset (Fin n)) (W : Finset (Fin n)) (J : Finset (Fin m))
    (r : ℕ) (part : Finset (Finset (Fin n))) (visited : part⊆W.powerset) :
    |part.sum (fun D=>(-1:ℤ)^D.card*((J.filter (fun j=>Disjoint D (sets j))).card.choose r:ℤ))| ≤
      (2:ℤ)^(W.card+J.card) := by
  let f := fun D : Finset (Fin n) => (-1:ℤ)^D.card*((J.filter (fun j=>Disjoint D (sets j))).card.choose r:ℤ)
  have each (D : Finset (Fin n)) : |f D|≤(2:ℤ)^J.card := by
    simp only [f,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Int.abs_natCast]
    exact_mod_cast (Nat.choose_le_two_pow _ r).trans (Nat.pow_le_pow_right (by decide) (Finset.card_filter_le _ _))
  have num : part.card≤2^W.card := (Finset.card_le_card visited).trans_eq (Finset.card_powerset _)
  calc
    _ ≤ part.sum (fun D=>|f D|) := Finset.abs_sum_le_sum_abs f part
    _ ≤ part.sum (fun _=>(2:ℤ)^J.card) := Finset.sum_le_sum (fun D _=>each D)
    _ = (part.card:ℤ)*(2:ℤ)^J.card := by simp
    _ ≤ (2:ℤ)^W.card*2^J.card := by exact_mod_cast Nat.mul_le_mul_right (2^J.card) num
    _ = _ := (pow_add _ _ _).symm
