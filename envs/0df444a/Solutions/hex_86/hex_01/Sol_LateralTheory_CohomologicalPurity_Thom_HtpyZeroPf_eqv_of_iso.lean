-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.HtpyZeroPf.eqv_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:41:59.626853+00:00
-- url     : https://prove2.me/submissions/1bc7fea2-5e96-4801-9c58-944f032ed613

import Definitions.hex_a2.hex_8a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyPf
import Definitions.hex_95.hex_80.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyZeroPf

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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.HtpyZeroPf
namespace LateralTheory.CohomologicalPurity.Thom.HtpyZeroPf
theorem _root_.solution {R : Type} [CommRing R] {E E' : Spc} (f : E ⟶ E') [IsIso f] (F : Shv R) : Eqv R f F := by
  intro n
  refine Function.bijective_iff_has_inverse.2 ⟨pull R (inv f) F n, fun x => ?_, fun x => ?_⟩
  · rw [← pull_comp, IsIso.inv_hom_id, pull_id]
  · rw [← pull_comp, IsIso.hom_inv_id, pull_id]
end LateralTheory.CohomologicalPurity.Thom.HtpyZeroPf
