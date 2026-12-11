-- Prove2me | solution 2 for QuantumAllostery.T32_large_dephasing_K1_upper_envelope
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:20:53.938564+00:00
-- url     : https://prove2.me/submissions/6fc452f9-fa99-41a5-b275-6519d79eb220

theorem solution (R : Int) (hR : 0 < R) :
    1 < 1 + R ∧ 1 < 1 + 2 * R :=
  ⟨by omega, by omega⟩
