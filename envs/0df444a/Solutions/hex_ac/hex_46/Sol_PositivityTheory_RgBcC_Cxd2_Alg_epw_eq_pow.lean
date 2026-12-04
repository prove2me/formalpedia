-- Prove2me | solution 1 for PositivityTheory.RgBcC.Cxd2.Alg.epw_eq_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:52:39.829955+00:00
-- url     : https://prove2.me/submissions/112e702b-05a6-4a79-8b49-a2f71ca54210

import Definitions.hex_a5.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InverseLineDerivatives_AtTraceT
import Definitions.hex_8b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingAdmissibleFacts
import Definitions.hex_7a.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLeOfHighestVectorRowOperatorStable
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_8c.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TrETransposeEqPhiSeq
import Definitions.hex_4f.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandValueNegation
import Definitions.hex_9d.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorCenterExpansion
import Definitions.hex_25.hex_d2.Def_P2M_RgBcC_ExtLExpand_7be38e40fc73
import Theorems.hex_4b.hex_47.Thm_GlobalTheory_CompanionTheory_WaveMult_GlTranspose_epw_succ
import Theorems.hex_93.hex_b2.Thm_GlobalTheory_CompanionTheory_WaveMult_GlTranspose_epw_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MvPolynomial
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxd2 PositivityTheory.RgBcC.Cxd2.Alg
open GlobalTheory.Mem.Gelf (rowE GlRel gelfC)
variable {n : ℕ}
namespace PositivityTheory.RgBcC.Cxd2.Alg
theorem _root_.solution {A : Type} [Ring A] (e : Fin n → Fin n → A) (m : ℕ) (a b : Fin n) :
    GlobalTheory.CompanionTheory.WaveMult.Epw e m a b = ((Matrix.of e) ^ m) a b := by
  induction m generalizing a b with
  | zero => rw [GlobalTheory.CompanionTheory.WaveMult.GlTranspose.epw_zero, pow_zero, Matrix.one_apply]
  | succ m ih =>
    rw [GlobalTheory.CompanionTheory.WaveMult.GlTranspose.epw_succ, pow_succ', Matrix.mul_apply]
    exact Finset.sum_congr rfl fun c _ => by rw [ih, Matrix.of_apply]
end PositivityTheory.RgBcC.Cxd2.Alg
