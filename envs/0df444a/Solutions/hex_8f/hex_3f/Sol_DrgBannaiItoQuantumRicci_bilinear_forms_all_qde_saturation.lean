-- Prove2me | solution 1 for DrgBannaiItoQuantumRicci.bilinear_forms_all_qde_saturation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T09:06:52.454015+00:00
-- url     : https://prove2.me/submissions/84f5d48d-60ae-468a-9cb8-81a789ffa1ea

import Mathlib

theorem solution (q A B : Int) (hq : q ≥ 2) (hA : A ≥ 3) (hB : B ≥ 3) :
    let k := (q - 1) * A * B
    let a1 := (q - 1) * (A + B - 1) - 1
    let c2 := q * (q + 1)
    let f4c (x : Int) := 4 * (x * x - a1 * x) + (2 * k + a1) * c2 - 4 * k + 4 * c2
    f4c ((q - 1) * (A - 1) - 1) > (a1 + 4) * c2 ∧
    f4c ((q - 1) * (B - 1) - 1) > (a1 + 4) * c2 ∧
    f4c (-1)                    > (a1 + 4) * c2 ∧
    f4c (-q)                    > (a1 + 4) * c2 := by
  intro k a1 c2 f4c
  simp only [f4c, k, a1, c2]
  obtain ⟨p, hp, rfl⟩ : ∃ p, 0 ≤ p ∧ q = p + 2 := ⟨q - 2, by linarith, by ring⟩
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 ≤ a ∧ A = a + 3 := ⟨A - 3, by linarith, by ring⟩
  obtain ⟨b, hb, rfl⟩ : ∃ b, 0 ≤ b ∧ B = b + 3 := ⟨B - 3, by linarith, by ring⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [gt_iff_lt, ← sub_pos]; ring_nf; positivity)
