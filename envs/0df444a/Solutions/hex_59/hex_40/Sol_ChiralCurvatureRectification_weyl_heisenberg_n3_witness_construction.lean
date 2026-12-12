-- Prove2me | solution 1 for ChiralCurvatureRectification.weyl_heisenberg_n3_witness_construction
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T12:58:04.476819+00:00
-- url     : https://prove2.me/submissions/69e22186-58f2-4a98-bfc6-def251666d09

import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem solution :
    (∀ i j : Fin 3, matH iHWitness i j = ZOmega.neg (iHWitness i j)) ∧
    (matTr3 iHWitness = ZOmega.zero) ∧
    (∀ a c : Fin 8, matTr3 (matMul3 (matH (whBasis c)) (whBasis a)) =
      if a = c then ⟨3, 0⟩ else ZOmega.zero) ∧
    (∀ a c : Fin 8,
      ZOmega.scale (6 * sqWitness a * sqWitness c) (mInt a c) =
      ZOmega.scale (120 * (sqWitness a * sqWitness a - sqWitness c * sqWitness c))
        (threeAlphaWitness a c)) ∧
    (∀ a c : Fin 8, mInt a c = ZOmega.conj (mInt c a)) ∧
    (∀ a : Fin 8, mInt a a = ZOmega.zero) := by
  decide +kernel
