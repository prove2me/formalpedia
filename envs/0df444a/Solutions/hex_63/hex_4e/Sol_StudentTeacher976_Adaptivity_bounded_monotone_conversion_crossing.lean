-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.bounded_monotone_conversion_crossing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:44:27.707945+00:00
-- url     : https://prove2.me/submissions/72ae17f1-778d-4ec3-a8bb-e1fe2f97ba2c

import Definitions.hex_f7.hex_bc.Def_StudentTeacher976_Adaptivity_InputConversion
set_option autoImplicit false
theorem solution (g : ℕ → ℕ) (hg : Monotone g)
    (n B : ℕ) (hpos : 1 ≤ g n) (hB : 0 < B) (hend : g (n * B) ≤ B) :
    ∃ k, 0 < k ∧ k ≤ B ∧ k = g (n * k) := by
  have hex : ∃ k, 0 < k ∧ g (n * k) ≤ k := ⟨B, hB, hend⟩
  let k := Nat.find hex
  have hk : 0 < k ∧ g (n * k) ≤ k := Nat.find_spec hex
  have hkle : k ≤ B := Nat.find_min' hex ⟨hB,hend⟩
  refine ⟨k, hk.1, hkle, ?_⟩
  apply Nat.le_antisymm
  · by_cases h1 : k = 1
    · simpa [h1] using hpos
    · have hprev : ¬ (0 < k - 1 ∧ g (n * (k - 1)) ≤ k - 1) :=
        Nat.find_min hex (show k - 1 < k by omega)
      have hm := hg (Nat.mul_le_mul_left n (Nat.sub_le k 1))
      omega
  · exact hk.2

