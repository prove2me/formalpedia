-- Prove2me | solution 1 for QuantumMorphogenesis.T29_standing_wave_exchange_z_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:24:56.262771+00:00
-- url     : https://prove2.me/submissions/250393aa-71ae-456d-9f55-b24ea26e4b7d

theorem solution (al be f k2 : Int) :
    (al * f) * (-(k2 * (be * f))) - (be * f) * (-(k2 * (al * f))) = 0 := by
  simp only [Int.mul_neg]
  have h1 : al * f * (k2 * (be * f)) = be * f * (k2 * (al * f)) := by ac_rfl
  rw [h1]
  omega
