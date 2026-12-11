-- Prove2me | solution 2 for QuantumImmunology.T13_noncommutativity_indestructible
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T22:54:11.148479+00:00
-- url     : https://prove2.me/submissions/24564c66-3441-4009-b8cc-52483f5c1126

theorem solution (I2 dr ds : Int)
    (hI : 0 < I2) (hr : 0 < dr) (hs : 0 < ds) :
    0 < I2 * dr * ds := by
  exact Int.mul_pos (Int.mul_pos hI hr) hs
