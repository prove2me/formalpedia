-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CV.ellFormula2J
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T04:46:44.259779+00:00
-- url     : https://prove2.me/submissions/ceabf55f-2844-4091-8432-5fdf88336092

import Definitions.hex_38.hex_24.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_ClassVanish
import Definitions.hex_8f.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotIntegralZero
import Definitions.hex_d8.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiscreteTopologyProdMap
import Definitions.hex_d7.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsQuotNormaliserIndicator
import Definitions.hex_ae.hex_04.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_EllFormula2J
import Theorems.hex_28.hex_68.Thm_PositivityTheory_Rg_BcB_CV_classVanish2
import Theorems.hex_67.hex_5d.Thm_GlobalTheory_CompanionTheory_MahlerAdelic_mahler
import Theorems.hex_19.hex_d0.Thm_GlobalTheory_CompanionTheory_Size_sizeBasic
import Theorems.hex_07.hex_04.Thm_GlobalTheory_CompanionTheory_TwUnfold_unfold2_of
import Theorems.hex_fb.hex_a7.Thm_PositivityTheory_Rg_BcB_D1_ellTerm
import Theorems.hex_d1.hex_93.Thm_PositivityTheory_Rg_BcB_D1_mahler
import Theorems.hex_d4.hex_d7.Thm_PositivityTheory_Rg_BcB_D1_sizeBasic
import Theorems.hex_95.hex_34.Thm_PositivityTheory_Rg_BcB_D4_ellFormula2_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CV
open PositivityTheory.Rg.BcB.D1 PositivityTheory.Rg.BcB.D4
namespace PositivityTheory.Rg.BcB.CV
theorem _root_.solution : EllFormula2J := ellFormula2_of (GlobalTheory.CompanionTheory.TwUnfold.unfold2_of mahler) ellTerm classVanish2 sizeBasic
end PositivityTheory.Rg.BcB.CV
