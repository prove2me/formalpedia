-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.toStkA_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:20:41.767424+00:00
-- url     : https://prove2.me/submissions/8e166488-6a7c-4177-a924-a319e388ab44

import Definitions.hex_0f.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsIsoPairOfEq
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped CategoryTheory.Obj
variable {A : Type} [CommRing A] {X : Scheme.{0}}
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution [IsLocalRing A] : Function.Injective (toStkA (cpt A)) := by
  have e := AlgebraicGeometry.ΓSpecIso_hom_stalkClosedPointIso_inv (CommRingCat.of A)
  have key : (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (Sp A).presheaf.germ ⊤ (cpt A) trivial =
      (AlgebraicGeometry.stalkClosedPointIso (CommRingCat.of A)).inv := by
    rw [Iso.inv_comp_eq]; exact e.symm
  have h5 : ∀ c, (AlgebraicGeometry.stalkClosedPointIso (CommRingCat.of A)).hom.hom
      ((AlgebraicGeometry.stalkClosedPointIso (CommRingCat.of A)).inv.hom c) = c := fun c =>
    congrArg (fun f => CommRingCat.Hom.hom f c) (Iso.inv_hom_id (AlgebraicGeometry.stalkClosedPointIso (CommRingCat.of A)))
  intro a b hab
  have h2 : (AlgebraicGeometry.stalkClosedPointIso (CommRingCat.of A)).inv.hom a =
      (AlgebraicGeometry.stalkClosedPointIso (CommRingCat.of A)).inv.hom b := by
    rw [← key]; exact hab
  rw [← h5 a, ← h5 b, h2]
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
