-- Prove2me | solution 2 for QuantumEpidemiology.T34_rabi_threshold_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:29:15.973978+00:00
-- url     : https://prove2.me/submissions/c40dcf84-2c74-4179-a639-3aede25238e5

theorem solution (c g w2 : Int) :
    2 * (g * g * g - c * (g * g) + w2 * g) - c * w2 =
      2 * g * (g * g + w2) - c * (2 * (g * g) + w2) := by
  simp only [Int.mul_add, Int.mul_sub]
  have h1 : 2 * g * (g * g) = 2 * (g * g * g) := by rw [Int.mul_assoc, Int.mul_assoc]
  have h2 : 2 * g * w2 = 2 * (w2 * g) := by rw [Int.mul_assoc, Int.mul_comm g w2]
  have h3 : c * (2 * (g * g)) = 2 * (c * (g * g)) := by rw [← Int.mul_assoc, Int.mul_comm c 2, Int.mul_assoc]
  omega
