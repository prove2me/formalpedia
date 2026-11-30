-- Prove2me | solution 1 for ColomboGeneralK2.recursivePf_congruence
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:25:08.707662+00:00
-- url     : https://prove2.me/submissions/704e6445-bf6c-44b7-bfd2-5b43deb0011f

import Definitions.hex_3a.hex_03.Def_ColomboGeneralK2_OddMVP1Signatures
import Definitions.hex_6a.hex_ff.Def_ColomboGeneralK2_PfAgreement
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_f6.hex_e6.Def_ColomboGeneralK2_OddPfaffianSquare
import Theorems.hex_e2.hex_f2.Thm_ColomboGeneralK2_finsetADMSRhs_pfRowTransform
import Theorems.hex_50.hex_c2.Thm_ColomboGeneralK2_pullbackFinset_coordinatePair
import Theorems.hex_be.hex_a9.Thm_ColomboGeneralK2_pullbackFinset_pfRowTransform_coordinatePair
import Theorems.hex_bb.hex_dd.Thm_ColomboGeneralK2_recursivePf_pullbackFinset


set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
noncomputable section
set_option maxRecDepth 10000
namespace ColomboGeneralK2
theorem _root_.solution {m : Nat}
    (A P : Matrix (Fin (2 * m)) (Fin (2 * m)) Real)
    (hA : ∀ i j, A j i = -A i j) :
    recursivePf m (P * A * P.transpose) = P.det * recursivePf m A := by
  let Z := coordinatePair (2 * m)
  let w := coordinateWeight A
  have hrepr : pullbackFinset Z w Finset.univ = A :=
    pullbackFinset_coordinatePair A hA
  calc
    recursivePf m (P * A * P.transpose) =
        recursivePf m (pullbackFinset (pfRowTransform P Z) w Finset.univ) := by
      rw [pullbackFinset_pfRowTransform_coordinatePair A P hA]
    _ = finsetADMSRhs m (pfRowTransform P Z) w Finset.univ :=
      recursivePf_pullbackFinset m _ _ _
    _ = P.det * finsetADMSRhs m Z w Finset.univ :=
      finsetADMSRhs_pfRowTransform P Z w Finset.univ
    _ = P.det * recursivePf m A := by
      rw [← recursivePf_pullbackFinset m Z w Finset.univ, hrepr]
end ColomboGeneralK2
