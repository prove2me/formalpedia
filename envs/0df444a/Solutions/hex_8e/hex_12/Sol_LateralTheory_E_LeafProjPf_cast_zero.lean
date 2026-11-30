-- Prove2me | solution 1 for LateralTheory.E.LeafProjPf.cast_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:30:21.530132+00:00
-- url     : https://prove2.me/submissions/fb307d34-cec2-4c9f-b470-a5b947343579

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_b3.hex_eb.Def_Development_EtaleCohomology_EtaleSheaves_LeafProjPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafProjPf
namespace LateralTheory.E.LeafProjPf
theorem _root_.solution (q : ℕ) {E : Spc} {n i n' i' : ℤ} (hn : n = n') (hi : i = i') :
    Ht.cast hn hi (0 : Ht q E n i) = 0 := by
  subst hn; subst hi; rfl
end LateralTheory.E.LeafProjPf
