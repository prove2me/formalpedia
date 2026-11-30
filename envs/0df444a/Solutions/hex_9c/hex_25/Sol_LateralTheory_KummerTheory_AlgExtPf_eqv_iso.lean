-- Prove2me | solution 1 for LateralTheory.KummerTheory.AlgExtPf.eqv_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:23:09.713106+00:00
-- url     : https://prove2.me/submissions/939040c2-d07e-4563-81b6-cec1390165bf

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_43.hex_b1.Def_Development_EtaleCohomology_KummerTheory_AlgExtPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.AlgExtPf
variable {R : Type} [CommRing R] (F : Shv R)
namespace LateralTheory.KummerTheory.AlgExtPf
theorem _root_.solution {E E' : Spc} (f : E ⟶ E') [IsIso f] : Eqv R f F := fun n => by
  refine Function.bijective_iff_has_inverse.2 ⟨pull R (inv f) F n, fun x => ?_, fun x => ?_⟩
  · rw [← pull_comp, IsIso.inv_hom_id, pull_id]
  · rw [← pull_comp, IsIso.hom_inv_id, pull_id]
end LateralTheory.KummerTheory.AlgExtPf
