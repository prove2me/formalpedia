-- Prove2me | solution 1 for LateralTheory.EtaleTrace.PtCover_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:43:25.873214+00:00
-- url     : https://prove2.me/submissions/f2b64a45-eb76-49c4-828c-02992dc14190

import Definitions.hex_c7.hex_51.Def_Development_EtaleCohomology_EtaleTrace_TorsionH0PointOfTwistCoverCocycle
import Definitions.hex_73.hex_f5.Def_Development_EtaleCohomology_EtaleTrace_PtCoverPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open LateralTheory LateralTheory.EtaleTrace
namespace LateralTheory.EtaleTrace
theorem _root_.solution : PtCover := by
  intro k _ _ T hT
  obtain ⟨Y, g, hg, y, hy⟩ := (Scheme.geometricFiber k).jointly_surjective T hT (𝟙 (S k))
  have hy' : y ≫ g = 𝟙 (S k) := hy
  have := T.downward_closed hg y
  rwa [hy'] at this
end LateralTheory.EtaleTrace
