-- Prove2me | solution 1 for GromovDistanceSNFCore.coprime_odd_tree_div
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:06:52.88216+00:00
-- url     : https://prove2.me/submissions/6ba511d2-8ec9-446a-bf4a-f41ec264e03c

theorem solution (g s0 p0 : Nat) :
    (2 * g) ∣ (2 * s0 * (g * p0)) := by
  refine ⟨s0 * p0, ?_⟩
  calc
    2 * s0 * (g * p0) = (2 * s0 * g) * p0 := (Nat.mul_assoc (2 * s0) g p0).symm
    _ = (2 * (s0 * g)) * p0 := by rw [Nat.mul_assoc 2 s0 g]
    _ = (2 * (g * s0)) * p0 := by rw [Nat.mul_comm s0 g]
    _ = ((2 * g) * s0) * p0 := by rw [← Nat.mul_assoc 2 g s0]
    _ = (2 * g) * (s0 * p0) := Nat.mul_assoc (2 * g) s0 p0
