-- Prove2me | solution 1 for ApollonianDescartesCaseyGeometry.pappus_arbelos_chain_all_n_tangency_and_height_law
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:17:15.213991+00:00
-- url     : https://prove2.me/submissions/d025ec2f-f31b-4ccd-aaf4-a52bd1d8994f

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem solution (a b n : Int) :
    let Dn := a ^ 2 + a * b + b ^ 2 * n ^ 2;
    let Dn1 := a ^ 2 + a * b + b ^ 2 * (n + 1) ^ 2;
    let Rn := a * b * (a + b);
    let Xn := a * (a + b) * (2 * a + b);
    let Yn := 2 * n * Rn;
    let Yn1 := 2 * (n + 1) * Rn;
    (Xn - Dn * (a + b)) ^ 2 + Yn ^ 2 = (Dn * (a + b) - Rn) ^ 2 ∧
    (Xn - Dn * a) ^ 2 + Yn ^ 2 = (Dn * a + Rn) ^ 2 ∧
    (Dn * Xn - Dn1 * Xn) ^ 2 + (Dn * Yn1 - Dn1 * Yn) ^ 2 = (Dn * Rn + Dn1 * Rn) ^ 2 := by
  dsimp only
  refine ⟨by grind, by grind, by grind⟩
