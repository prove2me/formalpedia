-- Prove2me | solution 1 for QuantumIonChannels.T20_boltzmann_break_dephasing_nogo
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:19:31.97075+00:00
-- url     : https://prove2.me/submissions/40150518-37ab-4b36-8352-501c8d54354d

theorem solution (A y : Int) (hA : A ≥ 0) (hy : y ≥ 0) (h4A2 : 4 * (A * A) ≥ 27) :
    4 * (A * A + A * y) ≥ 27 := by
  have hAy : A * y ≥ 0 := Int.mul_nonneg hA hy
  omega
