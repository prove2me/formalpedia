-- Prove2me | solution 1 for LateralTheory.E.ChowGraphCut.iterLine_isProper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:00:23.684135+00:00
-- url     : https://prove2.me/submissions/70d6bd5b-b801-4bb9-a38f-d98a9b9d6de7

import Definitions.hex_a3.hex_83.Def_Development_EtaleCohomology_EtaleSheaves_ChowLCut
import Definitions.hex_a6.hex_b1.Def_Development_EtaleCohomology_EtaleSheaves_ChowGraphCut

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
open LateralTheory LateralTheory.E LateralTheory.E.ChowGraphCut
namespace LateralTheory.E.ChowGraphCut
theorem _root_.solution {P S : Scheme.{0}} {q : P ⟶ S} (h : IterLine q) : IsProper q := by
  induction h with
  | iso e he => exact inferInstance
  | comp l k hl _ ih =>
    have := hl.1
    exact inferInstance
end LateralTheory.E.ChowGraphCut
