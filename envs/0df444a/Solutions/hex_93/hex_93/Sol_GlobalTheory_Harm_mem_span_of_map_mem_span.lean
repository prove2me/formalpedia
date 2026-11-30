-- Prove2me | solution 1 for GlobalTheory.Harm.mem_span_of_map_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:37:36.941337+00:00
-- url     : https://prove2.me/submissions/c55cfcf0-e0a9-44f5-a2b9-00e43eb916a5

import Mathlib
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CommuteRowOpRightMixedOp
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_Sl2NonnegWeightOfHighestWeightVector
import Definitions.hex_0f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsJointIntEigenvectorOfStable
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Definitions.hex_95.hex_14.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEqMulProdMinors
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EventuallyExistsMulIsLowerTriangular
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Theorems.hex_14.hex_81.Thm_GlobalTheory_Harm_coeffForm_smul_map
import Theorems.hex_13.hex_1c.Thm_GlobalTheory_Harm_coeffForm_mem_span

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
variable {F K σ : Type*} [Field F] [CommRing K] [Algebra F K]
namespace GlobalTheory.Harm
theorem _root_.solution [Nontrivial K] (V : Set (MvPolynomial σ F))
    {P : MvPolynomial σ F} (h : MvPolynomial.map (algebraMap F K) P ∈
      Submodule.span K (MvPolynomial.map (algebraMap F K) '' V)) : P ∈ Submodule.span F V := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one F (one_ne_zero (α := K))
  have := coeffForm_mem_span φ V h
  rwa [← one_smul K (MvPolynomial.map _ P), coeffForm_smul_map, hφ, one_smul] at this
end GlobalTheory.Harm
