-- Prove2me | solution 1 for LateralTheory.E.CorePf2.range_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:08:02.475128+00:00
-- url     : https://prove2.me/submissions/d53e452b-093f-4d55-b05e-61415b7b4ca6

import Definitions.hex_7c.hex_1e.Def_Development_EtaleCohomology_EtaleSheaves_CorePf
import Definitions.hex_f5.hex_9a.Def_Development_EtaleCohomology_EtaleSheaves_IsClosedImmersionOfCover

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open LateralTheory LateralTheory.E LateralTheory.E.CorePf2
namespace LateralTheory.E.CorePf2
theorem _root_.solution {S X₁ P : Scheme.{0}} (p₁ : X₁ ⟶ S) [IsProper p₁] (q : P ⟶ S) {V : Scheme.{0}}
    (γ : V ⟶ pullback p₁ q) : IsClosed (Set.range (γ.imageι ≫ pullback.snd p₁ q)) := by
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  exact (pullback.snd p₁ q).isClosedMap _ γ.imageι.isClosedEmbedding.isClosed_range
end LateralTheory.E.CorePf2
