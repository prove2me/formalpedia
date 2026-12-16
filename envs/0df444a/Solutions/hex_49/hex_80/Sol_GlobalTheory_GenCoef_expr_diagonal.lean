-- Prove2me | solution 1 for GlobalTheory.GenCoef.expr_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:21:07.577686+00:00
-- url     : https://prove2.me/submissions/39c4e674-8dcf-4c05-9f9c-4f7e6aab47de

import Mathlib
import Definitions.hex_57.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowSubst
import Definitions.hex_76.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChange
import Definitions.hex_0f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDualWeylWeightProjector
import Definitions.hex_f0.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowSubstDualWeylExpressibleMatrixMulClosedStatement
import Definitions.hex_bb.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixRowSubstitutionPolyDiagonalEqSumComponentsStatement
import Definitions.hex_82.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerRowOperatorMemDualWeylEndSubalgebraStatement
import Definitions.hex_57.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixRowSubstitutionPolyTransvectionEqSumStatement
import Definitions.hex_10.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalDegreeLeOfMemDualWeylLatticeStatement
import Definitions.hex_3a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneAddStrictLowerMemClosureTransvectionStatement
import Definitions.hex_d3.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneAddStrictUpperMemClosureTransvectionStatement
import Definitions.hex_fa.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericGaussFactorisationCoeffSmulInjectiveStatement
import Definitions.hex_93.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixRowSubstitutionPolyEqEvalGenericRowSubstitStatement
import Definitions.hex_50.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericRowSubstitutionCoeffExponentLeDegreeStatement
import Definitions.hex_8f.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericRowCoefMemCoefAlgebraOfDomain
import Theorems.hex_6e.hex_e3.Thm_GlobalTheory_GenCoef_rowSubst_diagonal_of_parts
import Theorems.hex_35.hex_c3.Thm_GlobalTheory_GenCoef_totalDegree_le_of_mem_of_parts
import Theorems.hex_44.hex_aa.Thm_GlobalTheory_GenCoef_expr_of_finset
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_d4.hex_74.Thm_GlobalTheory_IsLogBounded_diagonal
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.GradedWeylDivisibility
open GlobalTheory GlobalTheory.GenCoef
variable {O : Type} [CommRing O] {N : ℕ} {ν : Fin N → ℕ} {R : Type} [CommRing R] [Algebra O R]
namespace GlobalTheory.GenCoef
theorem _root_.solution (d : Fin N → R) : Expr O N ν R (Matrix.diagonal d) := by
  classical
  refine expr_of_finset (Fintype.piFinset (fun _ : Fin N => Finset.range (∑ a, ν a + 1))) _ (fun w => ∏ a, d a ^ w a)
    (fun w => GlobalTheory.ExpFrame.rowProj O N ν w) (fun w _ => Algebra.subset_adjoin (Or.inr ⟨w, rfl⟩)) (fun f => ?_)
  rw [rowSubst_diagonal_of_parts O N R d _ _ (totalDegree_le_of_mem_of_parts O N ν _ f.2)]
  rfl
end GlobalTheory.GenCoef
