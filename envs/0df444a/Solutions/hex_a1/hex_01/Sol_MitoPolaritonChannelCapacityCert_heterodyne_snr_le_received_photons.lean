-- Prove2me | solution 1 for MitoPolaritonChannelCapacityCert.heterodyne_snr_le_received_photons
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:14:30.575658+00:00
-- url     : https://prove2.me/submissions/68df43a6-7855-4d63-a361-792c8282f074

theorem solution (y x0 D : Int)
    (hy : 0 <= y) (hx0 : 0 <= x0) (hD : 0 < D) :
    y * D <= y * (x0 + D) := by
  have hle : D <= x0 + D := by omega
  have _ := hD
  exact Int.mul_le_mul_of_nonneg_left hle hy
