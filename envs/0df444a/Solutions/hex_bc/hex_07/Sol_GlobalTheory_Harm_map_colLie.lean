-- Prove2me | solution 1 for GlobalTheory.Harm.map_colLie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:30:34.229985+00:00
-- url     : https://prove2.me/submissions/62af2d67-1a55-4325-8b36-459f9abccdc4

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
theorem _root_.solution (f : R →+* S) (t : T) (k l : κ) (P : Poly R T p q κ) :
    MvPolynomial.map f (colLie R p q t k l P) = colLie S p q t k l (MvPolynomial.map f P) := by
  simp [colLie_apply, pderiv_map]
end GlobalTheory.Harm
