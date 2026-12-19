-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.eisenstein_final_of_separation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T02:01:11.771575+00:00
-- url     : https://prove2.me/submissions/2d91c6c5-09f7-4096-a237-1595a6d60d07

import Definitions.hex_47.hex_0d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_EFinalOf
import Definitions.hex_a8.hex_02.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_IsometrySymmetry_IsoVSymm
import Definitions.hex_d0.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitVectorIdentityStatement
import Definitions.hex_14.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_EisensteinFinalOfSeparation
import Theorems.hex_7e.hex_ac.Thm_GlobalTheory_T_limit_vector_identity
import Theorems.hex_52.hex_d0.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_FiniteDiscreteTypes_finDisc
import Theorems.hex_74.hex_4d.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_eFinal_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation
namespace PositivityTheory.Rg.BcB.SpectralAccumulation
theorem _root_.solution (hS : Sep4) : EFinal :=
  eFinal_of hS FiniteDiscreteTypes.finDisc (GlobalTheory.T.limit_vector_identity : LimVec)
end PositivityTheory.Rg.BcB.SpectralAccumulation
