-- Prove2me | solution 1 for GlobalTheory.Harm.rowHighest_orbitSpan_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T17:01:42.528856+00:00
-- url     : https://prove2.me/submissions/2b21a13a-6902-41ac-b4b3-a5fa2bf692e0

import Mathlib
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CommuteRowOpRightMixedOp
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_Sl2NonnegWeightOfHighestWeightVector
import Definitions.hex_0f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsJointIntEigenvectorOfStable
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Definitions.hex_95.hex_14.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEqMulProdMinors
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EventuallyExistsMulIsLowerTriangular
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Theorems.hex_c5.hex_e2.Thm_GlobalTheory_Harm_rowHighest_eq_orbitSpan
import Theorems.hex_45.hex_b2.Thm_GlobalTheory_Harm_span_map_rowHighest_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix TensorProduct
open GlobalTheory.MvPoly
open GlobalTheory GlobalTheory.Harm
namespace GlobalTheory.Harm
theorem _root_.solution {T : Type*} [Fintype T] {p q n : ℕ} (h : p + q ≤ n)
    (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ) (K : Type*) [Field K] [CharZero K] :
    rowHighest ℂ c c' = orbitSpan ℂ h c c' ∧ rowHighest K c c' = orbitSpan K h c c' ∧
      Submodule.span K (MvPolynomial.map (Int.castRingHom K) ''
        (rowHighest (κ := Fin n) ℤ c c' : Set (Poly ℤ T p q (Fin n)))) = rowHighest K c c' :=
  ⟨rowHighest_eq_orbitSpan h c c' ℂ, rowHighest_eq_orbitSpan h c c' K,
    span_map_rowHighest_int h c c' K⟩
end GlobalTheory.Harm
