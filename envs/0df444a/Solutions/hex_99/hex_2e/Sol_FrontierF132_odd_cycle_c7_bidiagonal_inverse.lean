-- Prove2me | solution 1 for FrontierF132.odd_cycle_c7_bidiagonal_inverse
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T00:58:57.786176+00:00
-- url     : https://prove2.me/submissions/28196432-8a7e-4553-b5e2-56845512d34b

theorem solution :
    let t00 : Int := 1; let t01 : Int := 1; let t02 : Int := 0
    let t10 : Int := 0; let t11 : Int := 1; let t12 : Int := 1
    let t20 : Int := 0; let t21 : Int := 0; let t22 : Int := 1
    let i00 : Int := 1; let i01 : Int := -1; let i02 : Int := 1
    let i10 : Int := 0; let i11 : Int := 1; let i12 : Int := -1
    let i20 : Int := 0; let i21 : Int := 0; let i22 : Int := 1
    t00 * i00 + t01 * i10 + t02 * i20 = 1 ∧
    t00 * i01 + t01 * i11 + t02 * i21 = 0 ∧
    t00 * i02 + t01 * i12 + t02 * i22 = 0 ∧
    t10 * i01 + t11 * i11 + t12 * i21 = 1 ∧
    t10 * i02 + t11 * i12 + t12 * i22 = 0 ∧
    t20 * i02 + t21 * i12 + t22 * i22 = 1 := by
  decide
