-- Prove2me | solution 1 for AugmentedRank.PowMem.symbMem
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:24:52.763582+00:00
-- url     : https://prove2.me/submissions/47246825-607b-490f-97cd-e80718f328d1

import Mathlib
import Definitions.hex_e6.hex_43.Def_AR_Basic

open Finset
open AugmentedRank
variable {n : ℕ}
variable (E : Finset (Finset (Fin n)))
variable {E}
theorem solution {t : ℕ} {a : Fin n → ℕ} (h : PowMem E t a) : SymbMem E t a := by
  classical
  intro C hC
  obtain ⟨P, hP, rfl, hs⟩ := h
  calc Multiset.card P = (P.map fun e => 1).sum := by simp
    _ ≤ (P.map fun e => ∑ i ∈ C, ind e i).sum := by
        apply Multiset.sum_map_le_sum_map
        intro e he
        obtain ⟨i, hie, hiC⟩ := hC e (hP e he)
        exact (show 1 ≤ ind e i by simp [ind, hie]).trans
          (single_le_sum (f := fun i => ind e i) (fun _ _ => Nat.zero_le _) hiC)
    _ = ∑ i ∈ C, (P.map ind).sum i := by
        clear hP hs
        induction P using Multiset.induction_on with
        | empty => simp
        | cons e P ih => simp [ih, Finset.sum_add_distrib]
    _ ≤ ∑ i ∈ C, a i := sum_le_sum fun i _ => hs i
