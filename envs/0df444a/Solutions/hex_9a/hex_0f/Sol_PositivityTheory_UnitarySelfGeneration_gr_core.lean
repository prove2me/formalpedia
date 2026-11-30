-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.gr_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:58:02.837509+00:00
-- url     : https://prove2.me/submissions/6993abe2-faf2-4cb3-a5e2-82b388beaa45

import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_b3.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductPullbackIffStatement
import Definitions.hex_0a.hex_2b.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_GramMatrixTwistedLieModels
import Theorems.hex_0f.hex_75.Thm_PositivityTheory_UnitarySelfGeneration_gr_one
import Theorems.hex_e5.hex_e9.Thm_PositivityTheory_UnitarySelfGeneration_gr_dual
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
namespace PositivityTheory.UnitarySelfGeneration
theorem _root_.solution {X : Scheme.{0}} {Ω R : Type} [Field Ω] [CommRing R] {x : Sp R ⟶ X} (hx : Mono x)
    (z : Sp ℂ ⟶ X) (s : R →+* ℂ) (k : R →+* Ω) (hz : spMap s ≫ x = z)
    {G G' : Over X} [GrpObj G] [GrpObj G'] {Gp : Over (Sp R)} [GrpObj Gp]
    {φ : Gp.left ⟶ G.left} {φ' : Gp.left ⟶ G'.left} (h : IsGrpPullback Gp G x φ) (h' : IsGrpPullback Gp G' x φ')
    (m : Sp (DualNumber Ω) ⟶ G.left) (m' : Sp (DualNumber Ω) ⟶ G'.left) (u : Sp (DualNumber Ω) ⟶ Gp.left)
    (hu : u ≫ φ = m) (hu' : u ≫ φ' = m') (v : epsAt z ⟶ G) (a : epsAt x ⟶ G) (ha1 : IsTanAt G x a)
    (ha2 : m = spMap (dualMap k) ≫ a.left) (ha3 : v.left = spMap (dualMap s) ≫ a.left) :
    ∃ (v₀ : epsAt (spMap s) ⟶ Gp) (v' : epsAt z ⟶ G') (a' : epsAt x ⟶ G'),
      v₀.left ≫ φ = v.left ∧ v₀.left ≫ φ' = v'.left ∧ IsTanAt G' x a' ∧ m' = spMap (dualMap k) ≫ a'.left ∧
        v'.left = spMap (dualMap s) ≫ a'.left := by
  have : Mono φ := (MorphismProperty.monomorphisms _).of_isPullback h.1.flip
    (MorphismProperty.monomorphisms.infer_property _)
  obtain ⟨l, hl1, hl2⟩ : ∃ l : Sp (DualNumber R) ⟶ Gp.left, l ≫ φ = a.left ∧
      l ≫ Gp.hom = spMap (algebraMap R (DualNumber R)) :=
    ⟨h.1.lift a.left _ (Over.w a), h.1.lift_fst _ _ _, h.1.lift_snd _ _ _⟩
  have w0 : (spMap (dualMap s) ≫ l) ≫ Gp.hom = spMap (algebraMap ℂ (DualNumber ℂ)) ≫ spMap s := by
    rw [Category.assoc, hl2]
    exact gr_dual _
  have w1 : (l ≫ φ') ≫ G'.hom = spMap (algebraMap R (DualNumber R)) ≫ x := by
    rw [Category.assoc, h'.1.w, ← Category.assoc, hl2]
  have w2 : ((spMap (dualMap s) ≫ l) ≫ φ') ≫ G'.hom = spMap (algebraMap ℂ (DualNumber ℂ)) ≫ z := by
    rw [Category.assoc, h'.1.w, ← Category.assoc, w0, Category.assoc, hz]
  refine ⟨Over.homMk _ w0, Over.homMk _ w2, Over.homMk _ w1, ?_, rfl, ?_, ?_, Category.assoc _ _ _⟩
  · exact (Category.assoc _ _ _).trans ((congrArg _ hl1).trans ha3.symm)
  · have e : spMap (TrivSqZeroExt.fstHom R R R).toRingHom ≫ l = (1 : Over.mk (𝟙 (Sp R)) ⟶ Gp).left := by
      rw [← cancel_mono φ]
      exact (Category.assoc _ _ _).trans ((congrArg _ hl1).trans
        (Eq.trans ha1 (gr_one h _ _ (Category.id_comp _)).symm))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ') e).trans (gr_one h' _ _ (Category.id_comp _)))
  · have e : u = spMap (dualMap k) ≫ l := by
      rw [← cancel_mono φ, hu, Category.assoc, hl1]
      exact ha2
    exact hu'.symm.trans ((congrArg (· ≫ φ') e).trans (Category.assoc _ _ _))
end PositivityTheory.UnitarySelfGeneration
