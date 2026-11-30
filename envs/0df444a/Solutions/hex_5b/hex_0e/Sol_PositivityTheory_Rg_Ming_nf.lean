-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.nf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:49:08.968083+00:00
-- url     : https://prove2.me/submissions/8c44f585-f34d-45f8-9f34-2890c53706f8

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_3d.hex_d6.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_ExtBasis
import Theorems.hex_78.hex_46.Thm_PositivityTheory_Rg_Ming_NfX_nf1
import Theorems.hex_99.hex_63.Thm_PositivityTheory_Rg_Ming_NfX_nf2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitWeil PositivityTheory.Tls2.Ming3
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming
namespace PositivityTheory.Rg.Ming
theorem _root_.solution : NfSt := by
  intro k _ _ _ _ n r j x hx
  exact ⟨NfX.nf1 x hx, fun c hc hb => NfX.nf2 x hx c hc hb⟩
end PositivityTheory.Rg.Ming
