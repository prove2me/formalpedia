-- Prove2me | solution 1 for GlobalTheory.RestTest.degFl_pLow_curve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:08:09.418478+00:00
-- url     : https://prove2.me/submissions/6b2fa467-ca56-4e47-a0bf-cf1cfd0685d0

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_3f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveClassDegreeComputationsStatement
import Definitions.hex_81.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApolMonomialLeft
import Definitions.hex_22.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeRenameInvariantStatement
import Definitions.hex_0d.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestClassSelfIntersection
import Theorems.hex_8f.hex_a8.Thm_GlobalTheory_RestTest_rename_pLow
import Theorems.hex_03.hex_a5.Thm_GlobalTheory_RestTest_rename_curveCl
import Theorems.hex_e1.hex_e6.Thm_GlobalTheory_T_flag_degree_rename_invariant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
noncomputable section
open GlobalTheory GlobalTheory.RestTest
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.RestTest
theorem _root_.solution (j : ℕ) (τ τ' : ι) :
    degFl ι N (pLow j τ 1 * curveCl ι N j) = degFl ι N (pLow j τ' 1 * curveCl ι N j) := by
  rw [← GlobalTheory.T.flag_degree_rename_invariant ι N (Equiv.swap τ τ') (pLow j τ 1 * curveCl ι N j), map_mul, rename_curveCl, rename_pLow,
    Equiv.swap_apply_left]
end GlobalTheory.RestTest
