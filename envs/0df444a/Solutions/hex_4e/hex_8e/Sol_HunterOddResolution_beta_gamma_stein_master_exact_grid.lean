-- Prove2me | solution 1 for HunterOddResolution.beta_gamma_stein_master_exact_grid
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:53:51.624019+00:00
-- url     : https://prove2.me/submissions/27e866b1-234e-4e11-9dea-ed2c5435d30a

theorem solution :
    let check_k2 (a b t : Int) : Prop :=
      let A := a + 1
      let B := b + 1
      let ht3_x6 := A * (A + 1) * (A + 2) - 3 * A * (A + 1) * B * t
                    + 3 * A * B * (B + 1) * t^2 - B * (B + 1) * (B + 2) * t^3
      let ht2_x2 := A * (A + 1) - 2 * A * B * t + B * (B + 1) * t^2
      let ht1_x1 := A - B * t
      ht3_x6 + 3 * (t - 1) * ht2_x2 = (a - b * t) * ht2_x2 + 2 * (a + b + 3) * t * ht1_x1
    check_k2 2 1 2 ∧ check_k2 3 2 3 ∧ check_k2 5 1 4 ∧
    check_k2 7 3 5 ∧ check_k2 10 9 2 ∧ check_k2 1 1 7 := by
  decide
