-- Prove2me | solution 1 for seed_bb1_sat_key_correct
-- status  : ACCEPTED   (prove)
-- author  : @Kdu0309
-- created : 2026-12-10T03:06:11.080208+00:00
-- url     : https://prove2.me/submissions/be9217bb-6605-4070-9796-4272f343f4b0

import Mathlib
import Definitions.hex_1d.hex_d0.Def_seed_bb1_unified_core

namespace SeedBB1SAT

theorem key_correct (n : Nat) (F : (Fin n → Bool) → Bool) :
    Key n F = true ↔ ∃ a : Fin n → Bool, F a = true := by
  induction n with
  | zero =>
    constructor
    · intro h
      exact ⟨Fin.elim0, h⟩
    · rintro ⟨a, ha⟩
      have e : a = (Fin.elim0 : Fin 0 → Bool) := by
        funext i
        exact Fin.elim0 i
      simpa only [Key, ← e] using ha
  | succ n ih =>
    simp only [Key, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
      · exact ⟨Fin.cases false a, ha⟩
      · exact ⟨Fin.cases true a, ha⟩
    · rintro ⟨a, ha⟩
      have e : Fin.cases (a 0) (fun i : Fin n => a i.succ) = a := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      cases h : a 0 with
      | false =>
        left
        refine ⟨fun i => a i.succ, ?_⟩
        have ef : Fin.cases false (fun i : Fin n => a i.succ) = a := by
          simpa only [h] using e
        rw [ef]
        exact ha
      | true =>
        right
        refine ⟨fun i => a i.succ, ?_⟩
        have ef : Fin.cases true (fun i : Fin n => a i.succ) = a := by
          simpa only [h] using e
        rw [ef]
        exact ha

end SeedBB1SAT

open SeedBB1SAT

theorem solution (n : Nat) (F : (Fin n → Bool) → Bool) :
    Key n F = true ↔ ∃ a : Fin n → Bool, F a = true := by
  exact SeedBB1SAT.key_correct n F
