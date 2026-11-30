-- Prove2me | solution 1 for LateralTheory.E.FiberCover.FibCover_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:04:05.605675+00:00
-- url     : https://prove2.me/submissions/83617ee3-bebf-42cc-b3f5-13b36a3be68e

import Definitions.hex_49.hex_95.Def_Development_EtaleCohomology_EtaleSheaves_LineOneCut
import Definitions.hex_a4.hex_6b.Def_Development_EtaleCohomology_EtaleSheaves_FibMapRange
import Theorems.hex_bf.hex_dd.Thm_LateralTheory_E_FiberCover_fibMap_open
import Theorems.hex_01.hex_53.Thm_LateralTheory_E_FiberCover_fibMap_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut
open LateralTheory LateralTheory.E LateralTheory.E.FiberCover
open LateralTheory.E.LineOneCut
namespace LateralTheory.E.FiberCover
theorem _root_.solution : FibCover := by
  intro A _ _ Z U V p ι₁ ι₂ h1 h2 hcov
  refine ⟨fibMap_open p ι₁, fibMap_open p ι₂, ?_⟩
  rw [fibMap_range, fibMap_range, ← Set.preimage_union, hcov, Set.preimage_univ]
end LateralTheory.E.FiberCover
