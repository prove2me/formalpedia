-- Prove2me | solution 1 for LateralTheory.E.E4.LeafOrdInfLocal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:45:48.339612+00:00
-- url     : https://prove2.me/submissions/a74b4af8-7859-4dcf-a827-290755e4685a

import Definitions.hex_cf.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafOrdInfHomPf
import Definitions.hex_c8.hex_78.Def_Development_EtaleCohomology_EtaleSheaves_LeafOrdInfLocalPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.E4
open Polynomial
namespace LateralTheory.E.E4
theorem _root_.solution (h1 : LeafFinInf) (h2 : LeafFinVal) (h3 : LeafClearDen) : LeafOrdInfLocal := by
  intro k B _ _ _ _ _ _ g hg hf
  obtain ⟨hT, hfd⟩ := h1 k B g hg hf
  obtain ⟨n, φ, hφ⟩ := h2 k (FractionRing B) _ hT hfd
  refine ⟨n, φ.comp (Units.map (algebraMap B (FractionRing B) : B →* FractionRing B)), fun u hu => ?_⟩
  obtain ⟨d, a, b, hb, heq⟩ := hφ (Units.map (algebraMap B (FractionRing B) : B →* FractionRing B) u) hu
  exact h3 k (FractionRing B) _ hT _ d a b hb heq
end LateralTheory.E.E4
