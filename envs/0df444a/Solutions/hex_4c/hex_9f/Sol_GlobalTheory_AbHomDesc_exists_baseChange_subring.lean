-- Prove2me | solution 1 for GlobalTheory.AbHomDesc.exists_baseChange_subring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:48:15.464549+00:00
-- url     : https://prove2.me/submissions/d8a3bf75-b094-4a5f-b793-1591bbdc3896

import Mathlib
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
import Definitions.hex_ca.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsNoetherianRingDualNumber_cfe0f04a08bf1696
import Definitions.hex_fa.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IotaCompTrans
import Definitions.hex_df.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDescendsToFinitelyGeneratedSubringStatement
import Definitions.hex_45.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsFiniteTypeSubringAdjoin
import Definitions.hex_4f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MorphismDescendsToSubring
import Definitions.hex_16.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SemistableExtensionMultiplesOfSemistable
import Definitions.hex_ab.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSmoothOfRelDimOfIsUnitProperFlat
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_da.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullbackFactor
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_b7.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianHomReductionDescendsFinitelyGenerated
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_2b.hex_c3.Thm_GlobalTheory_RatPointConn_of_isPullback
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_0d.hex_6a.Thm_GlobalTheory_isAbelianScheme_overPullback
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_e8.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isGrpPullback_factor
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.SqLift GlobalTheory.Published GlobalTheory.Published.GrothendieckMessing
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.AbHomDesc
namespace GlobalTheory.AbHomDesc
theorem _root_.solution : ∀ (R : Type) [CommRing R] (S S' : Subring R) (h : S ≤ S') (g : ℕ) (A : Over (Sp R)) [GrpObj A] (AS : Over (Sp S)) [GrpObj AS] (φ : A.left ⟶ AS.left), IsAbelianScheme AS → SmoothOfRelativeDimension g AS.hom → IsGrpPullback A AS (spMap S.subtype) φ → ∃ (AS' : Over (Sp S')) (_ : GrpObj AS') (φ' : A.left ⟶ AS'.left) (ρ : AS'.left ⟶ AS.left), IsAbelianScheme AS' ∧ SmoothOfRelativeDimension g AS'.hom ∧ IsGrpPullback A AS' (spMap S'.subtype) φ' ∧ IsGrpPullback AS' AS (spMap (Subring.inclusion h)) ρ ∧ φ' ≫ ρ = φ := by
  intro R _ S S' h g A _ AS _ φ hab hsm hφ
  have e : spMap S.subtype = spMap S'.subtype ≫ spMap (Subring.inclusion h) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
  have hf := ReciprocityTheory.ChartRestriction.G.Chart.isGrpPullback_factor (spMap (Subring.inclusion h)) (spMap S'.subtype)
    (hφ.congr e rfl)
  have hs : SmoothOfRelativeDimension g ((Over.pullback (spMap (Subring.inclusion h))).obj AS).hom := by
    exact (smoothOfRelativeDimension_isStableUnderBaseChange g).of_isPullback (IsPullback.of_hasPullback _ _) hsm
  exact ⟨_, inferInstance, _, pullback.fst _ _, isAbelianScheme_overPullback _ AS hab, hs, hf,
    isGrpPullback_pullback _ _, pullback.lift_fst _ _ _⟩
end GlobalTheory.AbHomDesc
