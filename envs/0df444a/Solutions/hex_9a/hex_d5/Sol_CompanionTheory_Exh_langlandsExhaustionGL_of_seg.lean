-- Prove2me | solution 1 for CompanionTheory.Exh.langlandsExhaustionGL_of_seg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T09:45:30.546942+00:00
-- url     : https://prove2.me/submissions/71a96657-a6ad-47c3-92e8-70e5aa02e6ef

import Definitions.hex_ae.hex_ed.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_ExhaustionOfThree
import Definitions.hex_20.hex_43.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_EmbeddingMiddleFactorTriple
import Definitions.hex_aa.hex_86.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_LUnlinkedIrrOfSeg
import Definitions.hex_01.hex_09.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_LanglandsMultisegmentsOfSeg
import Theorems.hex_49.hex_37.Thm_CompanionTheory_Exh_exhaustion_of_three
import Theorems.hex_04.hex_a2.Thm_CompanionTheory_Exh_irreducibleAdmissibleGL
import Theorems.hex_0a.hex_46.Thm_CompanionTheory_Exh_lUnlinkedIrr_of_seg
import Theorems.hex_88.hex_42.Thm_GlobalTheory_T_unlinked_commute_of_irreducible
import Theorems.hex_18.hex_85.Thm_P2M_CompanionTheory_Exh_midP__9c79a1ef2124
import Theorems.hex_82.hex_cb.Thm_P2M_CompanionTheory_Exh_refineP__f2723f7500e0
import Theorems.hex_87.hex_5e.Thm_P2M_CompanionTheory_Exh_swapP__b044b0c4067e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.Exh
namespace CompanionTheory.Exh
theorem _root_.solution (hZ : GlobalTheory.Published.SegmentRepresentation) : GlobalTheory.Published.LanglandsExhaustionGL :=
  exhaustion_of_three hZ (lUnlinkedIrr_of_seg hZ) fun k _ _ _ _ =>
    ⟨midP' k irreducibleAdmissibleGL, refineP' k,
      swapP' k (GlobalTheory.T.unlinked_commute_of_irreducible k irreducibleAdmissibleGL (lUnlinkedIrr_of_seg hZ k))⟩
end CompanionTheory.Exh
