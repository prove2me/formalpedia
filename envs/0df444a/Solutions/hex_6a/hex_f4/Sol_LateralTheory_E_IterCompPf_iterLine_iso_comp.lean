-- Prove2me | solution 1 for LateralTheory.E.IterCompPf.iterLine_iso_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:08:36.169893+00:00
-- url     : https://prove2.me/submissions/85014718-da2e-4be9-9a3e-071f877203d5

import Definitions.hex_a6.hex_b1.Def_Development_EtaleCohomology_EtaleSheaves_ChowGraphCut
import Definitions.hex_9b.hex_0a.Def_Development_EtaleCohomology_EtaleSheaves_IterCompPf
import Theorems.hex_35.hex_75.Thm_LateralTheory_E_IterCompPf_isLine_iso_comp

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
theorem _root_.solution {T S Y : Scheme.{0}} {k : T ⟶ S} (hk : IterLine k) (e : Y ⟶ T) [IsIso e] :
    IterLine (e ≫ k) := by
  cases hk with
  | iso k' hk' => exact IterLine.iso _ inferInstance
  | comp l k' hl hk' =>
    rw [← Category.assoc]
    exact IterLine.comp _ _ (isLine_iso_comp e hl) hk'
end LateralTheory.E.IterCompPf
