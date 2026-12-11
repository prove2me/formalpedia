-- Prove2me | solution 1 for QuantumMorphogenesis.T19_xy_heisenberg_concrete_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:22:25.865798+00:00
-- url     : https://prove2.me/submissions/a0d10e25-b4df-41b6-a0a5-aa21ddbdd1a2

theorem solution :
    let g : Int := 7
    let a : Int := 0
    let b : Int := 52
    let D : Int := 3
    let J : Int := 12
    let C0 := g * g - a * b
    let C1 := D * (2 * g) - J * (b - a)
    let C2 := D * D + J * J
    0 < C0 ∧ C1 < 0 ∧ 4 * C0 * C2 < C1 * C1 :=
  ⟨by omega, by omega, by omega⟩
