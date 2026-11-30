-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.Isomove.grp_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:37:44.953138+00:00
-- url     : https://prove2.me/submissions/0bc51922-590b-47da-bc97-97d04434fe0c

import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_a8.hex_23.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_MvSecValComp
import Definitions.hex_52.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WeilPairingPullbackIffStatement
import Definitions.hex_b9.hex_83.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LieModelTransportIsomorphism

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open PositivityTheory PositivityTheory.UnitarySelfGeneration
open PositivityTheory.UnitarySelfGeneration.Isomove
open PositivityTheory.UnitarySelfGeneration.Isomove
variable {X X' : Scheme.{0}} {G : Over X} {G' : Over X'} [GrpObj G] [GrpObj G'] {f : X' ⟶ X} {φ : G'.left ⟶ G.left}
  {g : X ⟶ X'} {ψ : G.left ⟶ G'.left} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {ξ' : Sp Ω ⟶ X'}
  {V : Type} [AddCommGroup V] [Module Ω V]
namespace PositivityTheory.UnitarySelfGeneration.Isomove
theorem _root_.solution (G : Over X) [GrpObj G] : IsGrpPullback G G (𝟙 X) (𝟙 G.left) := by
  refine ⟨IsPullback.id_horiz G.hom, ?_⟩
  intro T x y x₀ y₀ hx hy
  have key : ∀ (t : T.left ⟶ X), t = T.hom → ∀ (a b : Over.mk t ⟶ G),
      a.left = x.left → b.left = y.left → (a * b).left = (x * y).left := by
    intro t ht
    subst ht
    intro a b ha hb
    have e1 : a = x := Over.OverMorphism.ext ha
    have e2 : b = y := Over.OverMorphism.ext hb
    rw [e1, e2]
  exact (key _ (Category.comp_id _) x₀ y₀ (hx.trans (Category.comp_id _)) (hy.trans (Category.comp_id _))).trans
    (Category.comp_id _).symm
end PositivityTheory.UnitarySelfGeneration.Isomove
