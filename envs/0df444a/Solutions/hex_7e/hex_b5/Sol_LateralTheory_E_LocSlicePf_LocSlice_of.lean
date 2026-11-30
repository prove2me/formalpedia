-- Prove2me | solution 1 for LateralTheory.E.LocSlicePf.LocSlice_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:48:21.613977+00:00
-- url     : https://prove2.me/submissions/d1ee048b-de53-4740-ba64-21eb01cfc39a

import Definitions.hex_5b.hex_5f.Def_Development_EtaleCohomology_EtaleSheaves_LeafLocPf
import Definitions.hex_2a.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_LocalSlices
import Theorems.hex_fc.hex_b7.Thm_LateralTheory_E_LocSlicePf_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 HomologicalComplex
open LateralTheory LateralTheory.E LateralTheory.E.LocSlicePf
variable (R : Type) [CommRing R] (X : Scheme.{0})
namespace LateralTheory.E.LocSlicePf
theorem _root_.solution (hI : InjOver) : LateralTheory.E.LeafLocPf.LocSlice := by
  intro _ R _ X F G ⟨e⟩ n
  have := hI R X
  obtain ⟨i⟩ := gen (Scheme.etaleTopology.{0}.overPullback (ModuleCat.{1} (ULift.{1} R)) X)
    (sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op (Over.mk (𝟙 X))))
    (injectiveResolution F) (injectiveResolution G) e n
  exact ⟨i.toLinearEquiv.toAddEquiv⟩
end LateralTheory.E.LocSlicePf
