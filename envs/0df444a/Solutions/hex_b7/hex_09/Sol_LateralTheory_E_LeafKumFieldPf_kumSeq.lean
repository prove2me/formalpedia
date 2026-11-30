-- Prove2me | solution 1 for LateralTheory.E.LeafKumFieldPf.kumSeq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T22:42:27.43585+00:00
-- url     : https://prove2.me/submissions/16d00c56-631f-4af7-a88c-113175706966

import Definitions.hex_6d.hex_e5.Def_Development_EtaleCohomology_EtaleSheaves_IsChernClassCocycle
import Definitions.hex_b3.hex_43.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_ResMapNsmulHomotopy
import Definitions.hex_e0.hex_3f.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuPf
import Definitions.hex_6a.hex_1f.Def_Development_EtaleCohomology_EtaleSheaves_KummerFields_H0Naturality
import Definitions.hex_6b.hex_58.Def_Development_EtaleCohomology_EtaleSheaves_KummerFields_GmSecSurj
import Definitions.hex_ee.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumCut
import Definitions.hex_be.hex_e9.Def_Development_EtaleCohomology_EtaleSheaves_KummerFields
import Theorems.hex_8a.hex_0e.Thm_LateralTheory_E_LeafKumFieldPf_kumMu
import Theorems.hex_2d.hex_8b.Thm_LateralTheory_E_LeafKumFieldPf_etale_kummer_sequence_degree_zero_global_sections
import Theorems.hex_45.hex_dd.Thm_LateralTheory_E_H2CurveOrder_LeafKumSeqPf_LeafKumSeq_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafKumFieldPf
open LateralTheory.E.E4
namespace LateralTheory.E.LeafKumFieldPf
theorem _root_.solution : LateralTheory.E.LeafKumCut.LeafKumSeq :=
  LateralTheory.E.H2CurveOrder.LeafKumSeqPf.LeafKumSeq_of kumMu etale_kummer_sequence_degree_zero_global_sections
end LateralTheory.E.LeafKumFieldPf
