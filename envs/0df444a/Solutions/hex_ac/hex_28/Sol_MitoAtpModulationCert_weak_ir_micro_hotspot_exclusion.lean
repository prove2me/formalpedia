-- Prove2me | solution 1 for MitoAtpModulationCert.weak_ir_micro_hotspot_exclusion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:00:21.067552+00:00
-- url     : https://prove2.me/submissions/9861958f-e48c-4ad1-8fa4-93fe90145cf7

theorem solution (I_inc : Int) (_hPos : 0 < I_inc) (hWeak : I_inc <= 100) :
    73400 * I_inc < 7344000 := by
  have _h1 : 73400 * I_inc <= 73400 * 100 := Int.mul_le_mul_of_nonneg_left hWeak (by decide)
  omega
