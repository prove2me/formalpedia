-- Prove2me | solution 2 for QuantumChemotaxis.T13_resonant_saturation_invariant_value
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:01:19.663245+00:00
-- url     : https://prove2.me/submissions/ce159784-21fe-4e80-ade5-15e58a04cf65

theorem solution (A : Int) :
    A * (A * A) + 2 * (A * A) = (A * A) * (A + 2) ∧ (2 : Int) * 3 = 2 * (1 + 2) := by
  refine ⟨?_, by omega⟩
  have e1 : A * (A * A) = (A * A) * A := Int.mul_comm A (A * A)
  have e2 : 2 * (A * A) = (A * A) * 2 := Int.mul_comm 2 (A * A)
  rw [e1, e2, ← Int.mul_add]
