-- Prove2me | solution 1 for ApollonianDescartesCaseyGeometry.casey_four_by_four_tangent_determinant_heron_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:16:24.661605+00:00
-- url     : https://prove2.me/submissions/0fde63f7-2006-49ae-859c-23db6f206880

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem solution
    (t12 t13 t14 t23 t24 t34 : Int) :
    let a := t12 * t34;
    let b := t13 * t24;
    let c := t14 * t23;
    det4 0 (t12 ^ 2) (t13 ^ 2) (t14 ^ 2)
         (t12 ^ 2) 0 (t23 ^ 2) (t24 ^ 2)
         (t13 ^ 2) (t23 ^ 2) 0 (t34 ^ 2)
         (t14 ^ 2) (t24 ^ 2) (t34 ^ 2) 0
      = -(a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) := by
  dsimp only [det4, det3]
  grind
