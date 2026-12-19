-- Prove2me | solution 1 for CompanionTheory.Groth.grothendieckRingPolynomial_of_seg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T09:46:20.123003+00:00
-- url     : https://prove2.me/submissions/3ceb9ceb-bf46-4b27-afbd-4cadcc1135d6

import Mathlib
import Definitions.hex_e2.hex_53.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_GrothOfThree
import Definitions.hex_aa.hex_86.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_LUnlinkedIrrOfSeg
import Definitions.hex_20.hex_43.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_EmbeddingMiddleFactorTriple
import Definitions.hex_d6.hex_54.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_GrothendieckRingPolynomialOfSeg
import Theorems.hex_0a.hex_46.Thm_CompanionTheory_Exh_lUnlinkedIrr_of_seg
import Theorems.hex_4e.hex_c7.Thm_CompanionTheory_Groth_ClsOfF_comm_of
import Theorems.hex_6d.hex_f5.Thm_CompanionTheory_Groth_groth_of_three
import Theorems.hex_03.hex_cf.Thm_CompanionTheory_Tls2_BZGL_irreducibleAdmissibleGL_top
import Theorems.hex_18.hex_00.Thm_Formalism_FrobeniusOrbits_Principal_comm_of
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
open CompanionTheory CompanionTheory.Groth
namespace CompanionTheory.Groth
theorem _root_.solution (hZ : GlobalTheory.Published.SegmentRepresentation) : GlobalTheory.Published.GrothendieckRingPolynomial :=
  groth_of_three hZ (fun k _ _ _ _ => CompanionTheory.Exh.lUnlinkedIrr_of_seg hZ k) fun k _ _ _ _ =>
    ⟨CompanionTheory.Exh.midP' k CompanionTheory.Tls2.BZGL.irreducibleAdmissibleGL_top, CompanionTheory.Exh.refineP' k,
      CompanionTheory.Exh.swapP' k (ClsOfF.comm_of (CompanionTheory.Exh.lUnlinkedIrr_of_seg hZ k))⟩
end CompanionTheory.Groth
