-- Prove2me | solution 1 for GlobalTheory.T.limit_vector_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T01:31:20.645373+00:00
-- url     : https://prove2.me/submissions/e1a39078-2018-4772-8fa2-fecb1ce358be

import Mathlib
import Definitions.hex_dc.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitVectorIdentity
import Definitions.hex_98.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_InfinitesimalCharacterGlue
import Definitions.hex_d0.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitVectorIdentityStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_6c.hex_f0.Thm_GlobalTheory_CompanionTheory_LimV_limVec
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation
set_option maxHeartbeats 1000000
namespace PositivityTheory.Rg.BcB.SpectralAccumulation
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.Rg.BcB.SpectralAccumulation.LimVec := by
  first | exact @GlobalTheory.CompanionTheory.LimV.limVec | exact GlobalTheory.CompanionTheory.LimV.limVec | (intros; apply GlobalTheory.CompanionTheory.LimV.limVec <;> assumption)
end _root_.GlobalTheory.T
end PositivityTheory.Rg.BcB.SpectralAccumulation
