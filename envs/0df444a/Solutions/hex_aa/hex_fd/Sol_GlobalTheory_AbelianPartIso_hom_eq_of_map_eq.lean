-- Prove2me | solution 1 for GlobalTheory.AbelianPartIso.hom_eq_of_map_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:06:17.144306+00:00
-- url     : https://prove2.me/submissions/d64925d1-ad15-4470-9bc5-619da4bb21b8

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_65.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatQuotientIsoOfSameKernel
import Definitions.hex_e1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValueAtUnitSection
import Definitions.hex_44.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AbelianPartIsoIsMonHomAndRigidified
import Theorems.hex_02.hex_bd.Thm_GlobalTheory_sec_eq_zero_and_hom_eq_of_thickenings


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.AbelianPartIso
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
namespace GlobalTheory.AbelianPartIso
theorem _root_.solution {R : Type} [CommRing R] [IsNoetherianRing R] {I : Ideal R}
    (hI : I ≤ Ideal.jacobson ⊥) (H : Over (Spec (CommRingCat.of R))) [GrpObj H] [Smooth H.hom]
    [GeometricallyConnected H.hom] {Y : Over (Spec (CommRingCat.of R))} [IsSeparated Y.hom]
    (f g : H ⟶ Y)
    (h : ∀ n, (Over.pullback (thick R I n)).map f = (Over.pullback (thick R I n)).map g) : f = g := by
  refine (sec_eq_zero_and_hom_eq_of_thickenings R I hI H).2 Y f g fun n => ?_
  have k : ∀ f : H ⟶ Y, ((Over.pullback (thick R I n)).map f).left ≫ pullback.fst Y.hom (thick R I n) =
      pullback.fst H.hom (thick R I n) ≫ f.left := fun f => pullback.lift_fst _ _ _
  exact (k f).symm.trans ((congrArg (fun φ => φ.left ≫ pullback.fst Y.hom (thick R I n)) (h n)).trans (k g))
end GlobalTheory.AbelianPartIso
