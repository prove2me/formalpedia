-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.Isomove.extends_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:50:16.7857+00:00
-- url     : https://prove2.me/submissions/bd2e429f-1914-4302-b468-9f5895ecb699

import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_a8.hex_23.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_MvSecValComp
import Definitions.hex_52.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WeilPairingPullbackIffStatement
import Definitions.hex_b9.hex_83.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LieModelTransportIsomorphism
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_4d.hex_e5.Thm_PositivityTheory_UnitarySelfGeneration_Isomove_mv_bc
import Theorems.hex_9c.hex_30.Thm_PositivityTheory_UnitarySelfGeneration_Isomove_mv_dual_comp
import Theorems.hex_d4.hex_03.Thm_PositivityTheory_UnitarySelfGeneration_Isomove_mv_tan
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
theorem _root_.solution (hψ : IsGrpPullback G G' g ψ) (fg : f ≫ g = 𝟙 _) (hξ : ξ' ≫ f = ξ)
    {M : LieModel G ξ V} {M' : LieModel G' ξ' V} (hM : ∀ e, (M.pt e).left ≫ ψ = (M'.pt e).left)
    (q' : Cpt ξ') (q : Cpt ξ) (σ : X.presheaf.stalk q.1 →+* X'.presheaf.stalk q'.1)
    (h1 : spMap σ ≫ X.fromSpecStalk q.1 = X'.fromSpecStalk q'.1 ≫ f) (h2 : (genMap ξ' q').comp σ = genMap ξ q)
    (e : V) (v) (hv : M.Extends q e v) :
    ∃ v', M'.Extends q' e v' ∧ v'.left = spMap (dualMap σ) ≫ v.left ≫ ψ := by
  obtain ⟨v1, hv1, ht1⟩ := mv_bc (G := G) σ (x := X.fromSpecStalk q.1) (x' := X'.fromSpecStalk q'.1 ≫ f) h1 v
  have hw : (v1.left ≫ ψ) ≫ G'.hom = (epsAt (X'.fromSpecStalk q'.1)).hom := by
    rw [Category.assoc, hψ.1.w, ← Category.assoc, Over.w v1]
    simp [epsAt, fg]
    rfl
  let v' : epsAt (X'.fromSpecStalk q'.1) ⟶ G' := Over.homMk (v1.left ≫ ψ) hw
  have hgx : (X'.fromSpecStalk q'.1 ≫ f) ≫ g = X'.fromSpecStalk q'.1 := by
    rw [Category.assoc, fg, Category.comp_id]
  have key : spMap (dualMap (genMap ξ q)) = spMap (dualMap (genMap ξ' q')) ≫ spMap (dualMap σ) := by
    rw [mv_dual_comp, h2]
  refine ⟨v', ⟨mv_tan hψ hgx (v' := v1) (v := v') rfl (ht1 hv.1), ?_⟩, ?_⟩
  · rw [← hM e, hv.2]
    show spMap (dualMap (genMap ξ q)) ≫ v.left ≫ ψ = spMap (dualMap (genMap ξ' q')) ≫ v1.left ≫ ψ
    rw [key, hv1]
    simp only [Category.assoc]
  · show v1.left ≫ ψ = _
    rw [hv1, Category.assoc]
end PositivityTheory.UnitarySelfGeneration.Isomove
