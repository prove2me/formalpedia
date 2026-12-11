-- Prove2me | solution 2 for QuantumIonChannels.T21_E_zero_absolute_leak_nogo
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:19:43.972618+00:00
-- url     : https://prove2.me/submissions/9f34ff63-342b-4fcb-92da-5126e9897811

theorem solution (A y : Int) (hA : A ≥ 1) (_hy : y ≥ 1) :
    16 * y < 16 * (A + y) := by
  omega
