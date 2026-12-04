-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocalThetaTranslation.thetaE_phiU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:19:40.650864+00:00
-- url     : https://prove2.me/submissions/bf220cfe-3a7b-442f-998a-87e346611cba

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_20.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsConjEqSign
import Theorems.hex_ad.hex_9c.Thm_GlobalTheory_CompanionTheory_LocalThetaTranslation_phi_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_7f.hex_41.Thm_PositivityTheory_Rg_BcB_G8_phiU_inv_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open GlobalTheory.CuspRep GlobalTheory.BCT
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocalThetaTranslation
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CompanionTheory.LocalThetaTranslation
theorem _root_.solution (n : ℕ) : (thetaE E n (PhiU n E)).val = GlobalTheory.Tw.Phi n E := by
  change ((((PhiU n E)⁻¹).val).map (conjE E))ᵀ = _
  rw [phiU_inv_val, Matrix.transpose_map, Matrix.transpose_transpose, phi_map]
end GlobalTheory.CompanionTheory.LocalThetaTranslation
