-- Prove2me | solution 2 for ChiralCurvatureRectification.weyl_heisenberg_n3_witness_construction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:38:15.402977+00:00
-- url     : https://prove2.me/submissions/efa5e8e0-9cd8-412c-9a19-15e3bc1b53a2

import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ
import Theorems.hex_d7.hex_c3.Thm_ChiralCurvatureRectification_iHWitness_eq_fast
import Theorems.hex_21.hex_7a.Thm_ChiralCurvatureRectification_threeAlpha_eq_fast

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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [iHWitness_eq_fast]; decide
  · rw [iHWitness_eq_fast]; decide
  · decide
  · intro a c
    rw [threeAlpha_eq_fast]
    revert a c
    decide
  · decide
  · decide
