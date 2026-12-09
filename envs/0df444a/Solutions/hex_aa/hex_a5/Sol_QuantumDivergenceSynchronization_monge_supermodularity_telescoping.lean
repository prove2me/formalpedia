-- Prove2me | solution 1 for QuantumDivergenceSynchronization.monge_supermodularity_telescoping
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:41:28.296796+00:00
-- url     : https://prove2.me/submissions/91f75f0c-765d-4163-be8f-e8711dbcab33

theorem solution (m11 m12 m13 m14 m21 m22 m23 m24 : Int) :
    (m11 - m13 - m21 + m23) = (m11 - m12 - m21 + m22) + (m12 - m13 - m22 + m23) ∧
    (m11 - m14 - m21 + m24) = (m11 - m12 - m21 + m22) + (m12 - m13 - m22 + m23) + (m13 - m14 - m23 + m24) :=
  ⟨by omega, by omega⟩
