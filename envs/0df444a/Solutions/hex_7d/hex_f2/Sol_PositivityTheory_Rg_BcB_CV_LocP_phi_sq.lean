-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CV.LocP.phi_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:12:36.238766+00:00
-- url     : https://prove2.me/submissions/aaf367df-a593-4e84-8239-681a91eb3a21

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_64.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedCentralizerIsNormOneTorus
import Definitions.hex_17.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormOneMulCompactOfTwistedNormCompact
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_fc.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwCentPreservesFlag
import Definitions.hex_df.hex_b4.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_DensityPointOfCornerSimple
import Definitions.hex_0e.hex_bb.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_IsCompactEntryBall
import Theorems.hex_58.hex_df.Thm_GlobalTheory_Tw_Model_Phi_transpose
import Theorems.hex_2e.hex_37.Thm_GlobalTheory_Tw_Model_transpose_mul_Phi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc
open scoped Pointwise
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CV PositivityTheory.Rg.BcB.CV.LocP
variable {n : ℕ}
namespace PositivityTheory.Rg.BcB.CV.LocP
theorem _root_.solution : ((phiU n)⁻¹ * (phiU n)⁻¹).val = ((-1 : ℂ) ^ (n - 1)) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  change (GlobalTheory.Tw.Phi n ℂ)ᵀ * (GlobalTheory.Tw.Phi n ℂ)ᵀ = _
  nth_rewrite 2 [GlobalTheory.Tw.Model.Phi_transpose]
  rw [Matrix.mul_smul, GlobalTheory.Tw.Model.transpose_mul_Phi]
end PositivityTheory.Rg.BcB.CV.LocP
