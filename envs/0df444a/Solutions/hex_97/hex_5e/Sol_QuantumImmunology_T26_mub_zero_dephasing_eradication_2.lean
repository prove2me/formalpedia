-- Prove2me | solution 2 for QuantumImmunology.T26_mub_zero_dephasing_eradication
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T22:58:10.890776+00:00
-- url     : https://prove2.me/submissions/400959cb-79f4-4f20-b8cc-68a32a2079bd

theorem solution (alpha : Int) (_ha : 0 < alpha) :
    (alpha + alpha) = 2 * alpha := by
  omega
