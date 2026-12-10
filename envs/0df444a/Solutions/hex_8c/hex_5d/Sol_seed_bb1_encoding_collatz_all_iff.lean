-- Prove2me | solution 1 for seed_bb1_encoding_collatz_all_iff
-- status  : ACCEPTED   (prove)
-- author  : @Kdu0309
-- created : 2026-12-10T02:43:37.852672+00:00
-- url     : https://prove2.me/submissions/2099788d-29ee-4a44-a7a5-93ad1d659c47

import Mathlib
import Definitions.hex_51.hex_e0.Def_seed_bb1_encoding_core

namespace SeedBB1

theorem initial_ahead (M : Machine) : ahead M initial := by
  exact ⟨rfl, fun _ _ => rfl⟩

end SeedBB1

namespace SeedBB1

theorem step_ahead (M : Machine) (h : M.onZero.stop = false)
    (c : Config) (hc : ahead M c) : ahead M (step M c) := by
  rcases hc with ⟨hh, hb⟩
  have hz : c.tape c.head = false := by
    apply hb
    split <;> omega
  simp only [step, hh, Bool.false_eq_true, if_false, hz]
  refine ⟨h, ?_⟩
  intro i hi
  by_cases hd : M.onZero.right = true
  · simp [hd] at hi
    have hne : i ≠ c.head := by omega
    simp only [hne, if_false]
    apply hb
    simp [hd]
    omega
  · have hf : M.onZero.right = false := by
      cases he : M.onZero.right <;> simp_all
    simp [hf] at hi
    have hne : i ≠ c.head := by omega
    simp only [hne, if_false]
    apply hb
    simp [hf]
    omega

end SeedBB1

namespace SeedBB1

theorem run_ahead (M : Machine) (h : M.onZero.stop = false)
    (k : Nat) : ahead M (run M k) := by
  induction k with
  | zero => exact initial_ahead M
  | succ k ih => exact step_ahead M h _ ih

end SeedBB1

namespace SeedBB1

theorem accepts_correct (M : Machine) :
    accepts M = true ↔ ∃ k : Nat, (run M k).halted = true := by
  constructor
  · intro h
    exact ⟨1, by simpa [run, step, initial, accepts] using h⟩
  · rintro ⟨k, hk⟩
    cases h : M.onZero.stop with
    | false =>
      have hh := (run_ahead M h k).1
      rw [hh] at hk
      contradiction
    | true => exact h

end SeedBB1

namespace SeedBB1

theorem encode_correct (b : Bool) : accepts (encode b) = b := rfl

end SeedBB1

namespace SeedBB1Encoding

theorem stops_iff (b : Bool) : Stops b ↔ b = true := by
  unfold Stops
  rw [← SeedBB1.accepts_correct, SeedBB1.encode_correct]

end SeedBB1Encoding

namespace SeedBB1Encoding

theorem collatz_point (n t : Nat) :
    Stops (collatzBit n t) ↔ (SeedBB1Progress.step^[t]) n = 1 := by
  rw [stops_iff, collatzBit, decide_eq_true_eq]

end SeedBB1Encoding

namespace SeedBB1Encoding

theorem collatz_all_iff :
    (∀ n : Nat, 0 < n → ∃ t : Nat, Stops (collatzBit n t)) ↔
    (∀ n : Nat, 0 < n → ∃ t : Nat, (SeedBB1Progress.step^[t]) n = 1) := by
  simp only [collatz_point]

end SeedBB1Encoding

open SeedBB1Encoding

theorem solution :
    (∀ n : Nat, 0 < n → ∃ t : Nat, Stops (collatzBit n t)) ↔
    (∀ n : Nat, 0 < n → ∃ t : Nat, (SeedBB1Progress.step^[t]) n = 1) := by
  exact SeedBB1Encoding.collatz_all_iff
