-- Prove2me | solution 1 for PositivityTheory.ThKG.CayleyTransformDarboux.Emb.h_s
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:14:56.789485+00:00
-- url     : https://prove2.me/submissions/b602e5ea-5c07-4eb5-b1a1-6c4b64492f27

import Definitions.hex_14.hex_a5.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_SumPlSingle
import Definitions.hex_1b.hex_f9.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ParZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open FockH1Action PositivityTheory.KReal
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.CayleyTransformDarboux
variable {R S R₁ S₁ : ℕ}
namespace PositivityTheory.ThKG.CayleyTransformDarboux
namespace Emb
theorem _root_.solution (m : Emb R S R₁ S₁) {a} (h : a = .inl m.i ∨ a = .inr m.j) : m.h a = m.ε := if_pos h
end Emb
end PositivityTheory.ThKG.CayleyTransformDarboux
