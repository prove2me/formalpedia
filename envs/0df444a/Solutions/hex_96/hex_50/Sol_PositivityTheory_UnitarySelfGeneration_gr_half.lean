-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.gr_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:05:35.647459+00:00
-- url     : https://prove2.me/submissions/095abba6-aad6-4e4c-88a2-205782bbb559

import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_b3.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeInnerProductPullbackIffStatement
import Definitions.hex_0a.hex_2b.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_GramMatrixTwistedLieModels
import Theorems.hex_9a.hex_0f.Thm_PositivityTheory_UnitarySelfGeneration_gr_core
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie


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
theorem _root_.solution {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} (z : Sp ℂ ⟶ X)
    {G G' : Over X} [GrpObj G] [GrpObj G'] {Gp : Over (Spec (X.presheaf.stalk (centre z)))} [iG : GrpObj Gp]
    {φ : Gp.left ⟶ G.left} {φ' : Gp.left ⟶ G'.left} (h : IsGrpPullback Gp G (X.fromSpecStalk _) φ)
    (h' : IsGrpPullback Gp G' (X.fromSpecStalk _) φ') {L : LB G.left} {L' : LB G'.left}
    {V : Type} [AddCommGroup V] [Module Ω V] (M : LieModel G ξ V) (M' : LieModel G' ξ V)
    (tie : ∀ e, ∃ v : Sp (DualNumber Ω) ⟶ Gp.left, v ≫ φ = (M.pt e).left ∧ v ≫ φ' = (M'.pt e).left)
    (ip : ∀ (v₀ w₀ : epsAt (R := ℂ) (Spec.map (Scheme.stalkClosedPointTo z)) ⟶ Gp) (v w : epsAt z ⟶ G)
      (v' w' : epsAt z ⟶ G') (c : ℂ), v₀.left ≫ φ = v.left → w₀.left ≫ φ = w.left → v₀.left ≫ φ' = v'.left →
      w₀.left ≫ φ' = w'.left → HodgeIP G L z v w c → HodgeIP G' L' z v' w' c)
    {r : ℕ} (b : Fin r → V) (Γ : Matrix (Fin r) (Fin r) ℂ) (hG : M.GramAt L z b Γ) : M'.GramAt L' z b Γ := by
  obtain ⟨v, hv, hΓ⟩ := hG
  have hz : Spec.map (Scheme.stalkClosedPointTo z) ≫ X.fromSpecStalk (centre z) = z :=
    Scheme.Spec_stalkClosedPointTo_fromSpecStalk z
  have key : ∀ i, ∃ (v₀ : epsAt (R := ℂ) (Spec.map (Scheme.stalkClosedPointTo z)) ⟶ Gp) (v' : epsAt z ⟶ G'),
      v₀.left ≫ φ = (v i).left ∧ v₀.left ≫ φ' = v'.left ∧ M'.ValAt z (b i) v' := by
    intro i
    obtain ⟨hs, a, ⟨ha1, ha2⟩, ha3⟩ := hv i
    obtain ⟨u, hu, hu'⟩ := tie (b i)
    obtain ⟨v₀, v', a', k1, k2, k3, k4, k5⟩ := @gr_core X Ω (X.presheaf.stalk (centre z)) _ _
      (X.fromSpecStalk (centre z)) (inferInstanceAs (Mono (X.fromSpecStalk (centre z)))) z
      (Scheme.stalkClosedPointTo z).hom (genMap ξ ⟨centre z, hs⟩) hz G G' _ _ Gp iG φ φ' h h'
      _ _ u hu hu' (v i) a ha1 ha2 ha3
    exact ⟨v₀, v', k1, k2, hs, a', ⟨k3, k4⟩, k5⟩
  choose v₀ v' k1 k2 k3 using key
  exact ⟨v', k3, fun p q => ip (v₀ p) (v₀ q) _ _ _ _ _ (k1 p) (k1 q) (k2 p) (k2 q) (hΓ p q)⟩
end PositivityTheory.UnitarySelfGeneration
