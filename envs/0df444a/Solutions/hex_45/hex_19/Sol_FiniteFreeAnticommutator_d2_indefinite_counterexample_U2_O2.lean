-- Prove2me | solution 1 for FiniteFreeAnticommutator.d2_indefinite_counterexample_U2_O2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:40:15.648636+00:00
-- url     : https://prove2.me/submissions/01fc4a4d-2b75-499d-b533-53f5ad78f020

theorem solution :
    let a1 : Int := 1; let a2 : Int := -1
    let b1 : Int := 1; let b2 : Int := -1
    let s1 := a1 + a2; let s2 := a1 * a2
    let t1 := b1 + b2; let t2 := b1 * b2
    6 * ((s1 * s1) * (t1 * t1) - 16 * s2 * t2) + 4 * (((a1 - a2) * (a1 - a2)) * ((b1 - b2) * (b1 - b2))) = -32 ∧
    8 * ((s1 * s1) * (t1 * t1) - 16 * s2 * t2) + 4 * (((a1 - a2) * (a1 - a2)) * ((b1 - b2) * (b1 - b2))) = -64 := by
  decide
