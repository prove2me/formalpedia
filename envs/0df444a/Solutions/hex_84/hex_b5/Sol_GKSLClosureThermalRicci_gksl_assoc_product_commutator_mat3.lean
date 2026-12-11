-- Prove2me | solution 1 for GKSLClosureThermalRicci.gksl_assoc_product_commutator_mat3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:01:53.464061+00:00
-- url     : https://prove2.me/submissions/5e51bb96-8535-475d-a520-66ba97a640b8

import Definitions.hex_d0.hex_80.Def_GKSLClosureThermalRicci_88AVC0

open GKSLClosureThermalRicci

theorem solution (A B X : Mat3) (i j : Fin 3) :
    mat3Comm (mat3Mul A B) X i j =
      mat3Sub
        (mat3Add (mat3Mul A (mat3Comm B X)) (mat3Mul B (mat3Comm A X)))
        (mat3Comm B (mat3Comm A X)) i j := by
  simp only [mat3Comm, mat3Mul, mat3Add, mat3Sub]
  grind
