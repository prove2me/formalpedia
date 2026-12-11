-- Prove2me | solution 2 for QuantumAllostery.T12_p2_qmin_range_strict
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:15:57.043313+00:00
-- url     : https://prove2.me/submissions/96a4296b-b304-4bc1-9ca8-858ddeb03393

theorem solution (R : Int) (hR : 0 < R) :
    2 * (1 + 2 * R) < 4 * (1 + R) ∧ 4 * (1 + R) < 4 * (1 + 2 * R) :=
  ⟨by omega, by omega⟩
