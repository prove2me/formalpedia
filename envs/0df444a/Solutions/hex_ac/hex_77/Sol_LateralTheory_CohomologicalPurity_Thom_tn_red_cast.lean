-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.tn_red_cast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:39:09.525918+00:00
-- url     : https://prove2.me/submissions/d7ab29ea-4632-4e0f-8ec0-7ca091abe920

import Definitions.hex_a2.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCut
import Definitions.hex_b9.hex_9b.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTauNatPf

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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom
namespace LateralTheory.CohomologicalPurity.Thom
theorem _root_.solution {q r : ℕ} {E : Spc} {n i n' i' : ℤ} (hn : n = n') (hi : i = i')
    (x : Ht q E n i) : red q r E _ _ (x.cast hn hi) = Ht.cast hn hi (red q r E _ _ x) := by
  subst hn; subst hi; rfl
end LateralTheory.CohomologicalPurity.Thom
