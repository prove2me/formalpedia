-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Hz.evalMapHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:45:37.189138+00:00
-- url     : https://prove2.me/submissions/df4e3ef5-e6a3-480e-a9ce-c261c913607f

import Definitions.hex_32.hex_49.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensCutDef
import Definitions.hex_8b.hex_1c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafColHensPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Polynomial
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Hz
namespace LateralTheory.CohomologicalPurity.Hz
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (p : R[X]) (x : R) :
    (p.map f).eval (f x) = f (p.eval x) := by
  rw [eval_map, eval₂_at_apply]
end LateralTheory.CohomologicalPurity.Hz
