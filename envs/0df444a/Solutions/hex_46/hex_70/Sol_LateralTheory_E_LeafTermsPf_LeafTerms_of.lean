-- Prove2me | solution 1 for LateralTheory.E.LeafTermsPf.LeafTerms_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:07:37.096594+00:00
-- url     : https://prove2.me/submissions/6324da12-b2f4-4429-842b-4dd8bad59ceb

import Definitions.hex_c4.hex_59.Def_Development_EtaleCohomology_EtaleSheaves_LeafSSCut
import Definitions.hex_29.hex_f4.Def_Development_EtaleCohomology_EtaleSheaves_LeafTermsPf
import Theorems.hex_4f.hex_18.Thm_LateralTheory_E_LeafTermsPf_finite_of_iso
import Theorems.hex_a9.hex_1f.Thm_LateralTheory_E_LeafTermsPf_finite_single_of_H
import Theorems.hex_57.hex_0c.Thm_LateralTheory_E_LeafTermsPf_base_proper

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafTermsPf
variable {R : Type} [CommRing R]
namespace LateralTheory.E.LeafTermsPf
theorem _root_.solution : LateralTheory.E.LeafSSCut.LeafTerms := by
  intro _ R _ F Y X f _ r m hZ
  refine finite_of_iso ((chainsXIso R (cech f) r) ≪≫ (free R).mapIso (eIso f (r + 1)).symm) F m ?_
  exact finite_single_of_H _ F m (hZ _ _ (base_proper f (r + 1)))
end LateralTheory.E.LeafTermsPf
