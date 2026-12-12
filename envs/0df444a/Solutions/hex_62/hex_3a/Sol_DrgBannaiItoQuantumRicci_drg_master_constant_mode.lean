-- Prove2me | solution 1 for DrgBannaiItoQuantumRicci.drg_master_constant_mode
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T08:58:52.355913+00:00
-- url     : https://prove2.me/submissions/e7390526-2c07-418d-bb9f-b4c855529028


theorem solution (v k a1 c2 : Int) :
    ((2 * k + a1) * c2 - 4 * k + 4 * c2) * v - (2 * c2 - 4) * k * v - 4 * c2 * (v - 1)
      = (a1 * v + 4) * c2 := by
  intros
  first
    | (exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg ‹_› ‹_›) ‹_›) ‹_›)
    | (exact Int.mul_nonneg (Int.mul_nonneg ‹_› ‹_›) ‹_›)
    | (exact Int.mul_nonneg ‹_› ‹_›)
    | grind
    | omega
