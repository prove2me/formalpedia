-- Prove2me | solution 1 for GlobalTheory.GoodVal.isSemiAbelian_pullback_of_range_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:38:20.944835+00:00
-- url     : https://prove2.me/submissions/312e853b-df0e-4550-96a1-6a09041b893e

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_41.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GroupSchemeMorphismDescends
import Definitions.hex_e5.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsMonHomIffOfIsGrpPullback
import Definitions.hex_e4.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothGrpSchemeDescendsToFgSubring
import Definitions.hex_e8.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HomDescendsToFgIntermediateField
import Definitions.hex_ae.hex_52.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RangeSubsetAbelianLocusOfGoodReduction
import Theorems.hex_b2.hex_1f.Thm_GlobalTheory_GoodVal_fibre_of_range_subset
import Theorems.hex_e2.hex_90.Thm_GlobalTheory_GoodVal_isSemiAbelian_of_fibres
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
open GlobalTheory GlobalTheory.GoodVal
namespace GlobalTheory.GoodVal
theorem _root_.solution {S S' T : Scheme.{0}} (A₀ : Over S) [GrpObj A₀] [IsCommMonObj A₀]
    [Smooth A₀.hom] [IsSeparated A₀.hom] [QuasiCompact A₀.hom] {A : Scheme.{0}} {f : A ⟶ S'} {φ : A ⟶ A₀.left}
    {s : S' ⟶ S} (h : IsPullback φ f A₀.hom s) [IsProper f] [GeometricallyConnected f] (g : T ⟶ S)
    (hg : Set.range g ⊆ Set.range s) :
    IsSemiAbelian ((Over.pullback g).obj A₀) ∧ ∀ x, x ∈ abLocus ((Over.pullback g).obj A₀) := by
  let B := (Over.pullback g).obj A₀
  have hfib : ∀ (Ω : Type) [Field Ω] (t : Sp Ω ⟶ T),
      IsProper (pullback.snd B.hom t) ∧ GeometricallyConnected (pullback.snd B.hom t) := fun Ω _ t => by
    obtain ⟨h₁, h₂⟩ := fibre_of_range_subset h (t ≫ g) (by
      rintro _ ⟨x, rfl⟩; exact hg ⟨t x, rfl⟩)
    have hp := (IsPullback.of_hasPullback B.hom t).paste_horiz (isGrpPullback_pullback A₀ g).1
    have hq : IsPullback hp.isoPullback.hom (pullback.snd B.hom t) (pullback.snd A₀.hom (t ≫ g)) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by rw [hp.isoPullback_hom_snd, Category.comp_id]⟩
    exact ⟨MorphismProperty.of_isPullback (P := @IsProper) hq h₁,
      MorphismProperty.of_isPullback (P := @GeometricallyConnected) hq h₂⟩
  have : Smooth B.hom := inferInstanceAs (Smooth (pullback.snd _ _))
  have : IsSeparated B.hom := inferInstanceAs (IsSeparated (pullback.snd _ _))
  have : QuasiCompact B.hom := inferInstanceAs (QuasiCompact (pullback.snd _ _))
  exact ⟨isSemiAbelian_of_fibres B hfib, fun _ Ω _ _ t _ => (hfib Ω t).1⟩
end GlobalTheory.GoodVal
