-- Prove2me | solution 1 for SchurMultiplierRicci.collinear_veronese_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:03:56.905186+00:00
-- url     : https://prove2.me/submissions/0710d31f-12b3-4d91-b44e-4103a2d2ce87

theorem solution (u1 a : Int) (hu : u1 ≠ 0) (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    (a * a) * (u1 * u1) + (-1) * ((a * u1) * (a * u1)) = 0 ∧
    (a * a) * u1 + (-1) * (a * u1) ≠ 0 := by
  constructor
  · grind
  · have hlin : (a * a) * u1 + (-1) * (a * u1) = (a * (a - 1)) * u1 := by grind
    rw [hlin]
    intro hzero
    have ha1' : a - 1 ≠ 0 := by omega
    have h1 := Int.mul_eq_zero.mp hzero
    cases h1 with
    | inl h2 =>
      have h3 := Int.mul_eq_zero.mp h2
      cases h3 with
      | inl h4 => exact ha0 h4
      | inr h5 => exact ha1' h5
    | inr h6 => exact hu h6
