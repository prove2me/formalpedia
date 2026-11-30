-- Prove2me | solution 1 for GlobalTheory.Harm.fockInner_colLie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:30:31.90138+00:00
-- url     : https://prove2.me/submissions/2d0fac3b-8d09-4436-b388-005c9d23d746

import Mathlib
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CommuteRowOpRightMixedOp
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_Sl2NonnegWeightOfHighestWeightVector
import Definitions.hex_0f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsJointIntEigenvectorOfStable
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Definitions.hex_95.hex_14.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEqMulProdMinors
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EventuallyExistsMulIsLowerTriangular
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_5a.hex_76.Thm_GlobalTheory_Harm_colLie_apply
import Theorems.hex_57.hex_37.Thm_GlobalTheory_MvPoly_fockInner_X_mul_left
import Theorems.hex_e5.hex_d9.Thm_GlobalTheory_MvPoly_fockInner_pderiv_left
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Capelli.polar_apply



set_option autoImplicit false
open MvPolynomial Matrix TensorProduct
open GlobalTheory.MvPoly
open GlobalTheory GlobalTheory.Harm
variable {R S : Type*} [CommRing R] [CommRing S] {T κ : Type*} {p q n : ℕ}
namespace GlobalTheory.Harm
theorem _root_.solution (t : T) (k l : κ) (P Q : Poly ℂ T p q κ) :
    fockInner (colLie ℂ p q t k l P) Q = fockInner P (colLie ℂ p q t l k Q) := by
  rw [colLie_apply, colLie_apply, ← fockInnerₛₗ_apply, ← fockInnerₛₗ_apply]
  simp only [map_sub, map_sum, LinearMap.sub_apply, LinearMap.sum_apply, fockInnerₛₗ_apply,
    fockInner_X_mul_left, fockInner_pderiv_left]
end GlobalTheory.Harm
