-- Prove2me | solution 1 for GlobalTheory.AbelianPartIso.isMonHom_of_thickenings
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T07:45:42.981348+00:00
-- url     : https://prove2.me/submissions/0d905690-6d28-4222-ad3b-8000d0c5d30c

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_65.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatQuotientIsoOfSameKernel
import Definitions.hex_e1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValueAtUnitSection
import Definitions.hex_44.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AbelianPartIsoIsMonHomAndRigidified
import Theorems.hex_aa.hex_fd.Thm_GlobalTheory_AbelianPartIso_hom_eq_of_map_eq
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
    (hI : I ≤ Ideal.jacobson ⊥) {B B' : Over (Spec (CommRingCat.of R))} [GrpObj B] [GrpObj B']
    (hB : IsAbelianScheme B) (hB' : IsAbelianScheme B') (f : B' ⟶ B)
    (h : ∀ n, IsMonHom ((Over.pullback (thick R I n)).map f)) : IsMonHom f := by
  have := hB.proper
  have := hB'.smooth
  have := hB'.geomConnected
  refine ⟨?_, ?_⟩
  · have : Smooth (𝟙_ (Over (Spec (CommRingCat.of R)))).hom := inferInstanceAs (Smooth (𝟙 _))
    have : GeometricallyConnected (𝟙_ (Over (Spec (CommRingCat.of R)))).hom :=
      inferInstanceAs (GeometricallyConnected (𝟙 _))
    refine hom_eq_of_map_eq hI _ _ _ fun n => ?_
    have e := (h n).one_hom
    rw [Functor.obj.η_def, Functor.obj.η_def, Category.assoc, cancel_epi, ← Functor.map_comp] at e
    exact e
  · have : Smooth (B' ⊗ B').hom := inferInstanceAs (Smooth (pullback.fst B'.hom B'.hom ≫ B'.hom))
    have : GeometricallyConnected (B' ⊗ B').hom := by
      change GeometricallyConnected (pullback.fst B'.hom B'.hom ≫ B'.hom)
      exact GeometricallyConnected.comp _ _
    refine hom_eq_of_map_eq hI _ _ _ fun n => ?_
    have e := (h n).mul_hom
    rw [Functor.obj.μ_def, Functor.obj.μ_def, Category.assoc, Functor.LaxMonoidal.μ_natural_assoc,
      cancel_epi, ← Functor.map_comp, ← Functor.map_comp] at e
    exact e
end GlobalTheory.AbelianPartIso
