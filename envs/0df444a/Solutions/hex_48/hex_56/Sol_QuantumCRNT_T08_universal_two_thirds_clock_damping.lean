-- Prove2me | solution 1 for QuantumCRNT.T08_universal_two_thirds_clock_damping
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:35:51.775435+00:00
-- url     : https://prove2.me/submissions/8b300eb3-4c6a-447b-b680-27a2ea64f02d

theorem solution (km w : Int) :
    (-2) * km + 2 * km = 0 ∧ (-2) * (-6 * w) + (-12 * w) = 0 :=
  ⟨by omega, by omega⟩
