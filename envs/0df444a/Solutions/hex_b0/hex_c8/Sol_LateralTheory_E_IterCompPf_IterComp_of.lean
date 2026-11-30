-- Prove2me | solution 1 for LateralTheory.E.IterCompPf.IterComp_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:11:48.567146+00:00
-- url     : https://prove2.me/submissions/3ab99b5d-5280-4999-917a-8cddef7ec525

import Definitions.hex_a6.hex_b1.Def_Development_EtaleCohomology_EtaleSheaves_ChowGraphCut
import Definitions.hex_9b.hex_0a.Def_Development_EtaleCohomology_EtaleSheaves_IterCompPf
import Theorems.hex_6a.hex_f4.Thm_LateralTheory_E_IterCompPf_iterLine_iso_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.ChowLCut
open LateralTheory LateralTheory.E LateralTheory.E.IterCompPf
namespace LateralTheory.E.IterCompPf
theorem _root_.solution : LateralTheory.E.ChowGraphCut.IterComp := by
  intro P T S l k hl hk
  induction hl with
  | iso e he => exact iterLine_iso_comp hk e
  | comp l₁ k₁ hl₁ _ ih =>
    rw [Category.assoc]
    exact IterLine.comp _ _ hl₁ ih
end LateralTheory.E.IterCompPf
