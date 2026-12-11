-- Prove2me | solution 1 for QuantumKExtendibility.amplitude_damping_threshold_and_composition
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:34:16.205949+00:00
-- url     : https://prove2.me/submissions/a9092b38-a468-4303-8c15-d48073dc7f6a

import Mathlib.Tactic

theorem solution (k G D : Int) (hk : 1 ≤ k) (hG : G ≤ D) :
    (k * (D - G) ≤ D ↔ (k - 1) * D ≤ k * G) ∧
    ((k - 1) * D ≤ k * G → 0 ≤ D - k * (D - G) ∧ D - k * (D - G) ≤ D) := by
  refine ⟨⟨fun h => by nlinarith, fun h => by nlinarith⟩, fun h => ⟨by nlinarith, by nlinarith [mul_nonneg (by omega : (0:Int) ≤ k) (sub_nonneg.2 hG)]⟩⟩
