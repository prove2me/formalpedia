-- Prove2me | solution 1 for LateralTheory.E.PartCPfSplit.PartC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:11:46.286025+00:00
-- url     : https://prove2.me/submissions/7c008f0f-4e5d-463b-90c7-c7673d37bf82

import Definitions.hex_5b.hex_25.Def_Development_EtaleCohomology_EtaleSheaves_PartCPf
import Definitions.hex_45.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_PartCPfSplit
import Theorems.hex_b8.hex_08.Thm_LateralTheory_E_PartCPfSplit_split_of
import Theorems.hex_16.hex_a6.Thm_P2M_LateralTheory_E_PartCPf_PartC_of__c4a884bfd8d7


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial LateralTheory.E.PartDiagCut GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.PartCPfSplit
namespace LateralTheory.E.PartCPfSplit
theorem _root_.solution (hLoc : LateralTheory.E.HensCut.LocAIC) (hMS : LateralTheory.E.HensCut.MonicSplits) (hIP : LateralTheory.E.HensCut.IdemPart)
    (hA : LateralTheory.E.PartDiagCut.PartA) (hl : LateralTheory.E.PartCPf.Lift) : LateralTheory.E.PartDiagCut.PartC :=
  LateralTheory.E.PartCPf.PartC_of' (split_of hLoc hMS) hIP hA hl
end LateralTheory.E.PartCPfSplit
