-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Eig.IndexUAAux.conj_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:41:36.036754+00:00
-- url     : https://prove2.me/submissions/a4b83501-666e-4fa7-9f84-d89225db0deb

import Definitions.hex_19.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_EigInert
import Definitions.hex_6f.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_JacquetLemma
import Definitions.hex_10.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealWeight
import Definitions.hex_42.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantElementsGlValued
import Definitions.hex_d8.hex_4a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InertEigenvalues_IndexUA
import Theorems.hex_40.hex_e2.Thm_PositivityTheory_Rg_BcB_F_Eig_IndexUAAux_mul_exp_le_one_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG GlobalTheory.BCT GlobalTheory.BorelUMod GlobalTheory.LGrp
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.F.Eig.IndexUAAux
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
namespace PositivityTheory.Rg.BcB.F.Eig.IndexUAAux
theorem _root_.solution (y : WithZero (Multiplicative ℤ)) (a b : ℤ) :
    WithZero.exp a * y * WithZero.exp (-b) ≤ 1 ↔ y ≤ WithZero.exp (-(a - b)) := by
  have e : WithZero.exp a * y * WithZero.exp (-b) = y * WithZero.exp (a - b) := by
    rw [sub_eq_add_neg, WithZero.exp_add, mul_comm (WithZero.exp a) y, mul_assoc]
  rw [e, mul_exp_le_one_iff]
end PositivityTheory.Rg.BcB.F.Eig.IndexUAAux
