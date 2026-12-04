-- Prove2me | solution 1 for GlobalTheory.Frames.TestDescent.frMap_restrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:56:17.788024+00:00
-- url     : https://prove2.me/submissions/e7c21585-bba2-4b5a-83a8-973c2ddbe305

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_UnivFrame
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_27.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointBaseChangeLaws
import Definitions.hex_50.hex_16.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ReducedFiniteTypeIffTestRing
import Definitions.hex_b3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFactorOpenImmersion
import Definitions.hex_1a.hex_52.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ModuliPointFromFgSubalgebra
import Definitions.hex_3d.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFgSubalgebraDescAway
import Definitions.hex_33.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMapStatement
import Definitions.hex_62.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueFrameChangeByMatricesStatement
import Definitions.hex_4b.hex_41.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeExistsUniqueOfSamePointStatement
import Definitions.hex_a2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeByMatricesReflAndCompStatement
import Definitions.hex_a2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChangeStatement
import Definitions.hex_a9.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsOpenChartFramedPointTestRingStatement
import Definitions.hex_07.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniversalFrameTestRingStatement
import Definitions.hex_66.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UniversalFrameClassifiesFramedPointsStatement
import Definitions.hex_c3.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameEqOfBaseChangeInjectiveStatement
import Definitions.hex_16.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointsGluePrincipalCoverStatement
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointReducedFromTestRing
import Theorems.hex_b8.hex_f4.Thm_GlobalTheory_Frames_TestDescent_exists_lift_away
import Theorems.hex_73.hex_a2.Thm_GlobalTheory_Frames_TestDescent_away_algHom_ext
import Theorems.hex_25.hex_f3.Thm_GlobalTheory_FramedBaseChange_cancel
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_42.hex_00.Thm_GlobalTheory_SqZero_IsAway_cancel
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames
noncomputable section
open GlobalTheory GlobalTheory.Frames GlobalTheory.Frames.TestDescent
open GlobalTheory.FramedBaseChange
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.Frames.TestDescent
theorem _root_.solution {S : Type} [CommRing S] [Algebra c.F S]
    (y : FrPt Xo c S) (S₁ : Subalgebra c.F S) (h : S) (h₁ : S₁) (hh : (h₁ : S) = h)
    (κ : Localization.Away h₁ →ₐ[c.F] Localization.Away h)
    (hκ : ∀ s : S₁, κ (algebraMap S₁ _ s) = algebraMap S _ (s : S))
    (z : FrPt Xo c (Localization.Away h))
    (hz : FrMap (IsScalarTower.toAlgHom c.F S (Localization.Away h)) y z)
    (v : FrPt Xo c (Localization.Away h₁)) (hv : FrMap κ v z)
    (b : S₁) (θ : Localization.Away b →ₐ[c.F] Localization.Away (b : S))
    (hθ : ∀ s : S₁, θ (algebraMap S₁ _ s) = algebraMap S _ (s : S))
    (α : Localization.Away h₁ →ₐ[c.F] Localization.Away b)
    (hα : α.toRingHom.comp (algebraMap S₁ _) = algebraMap S₁ _)
    (w : FrPt Xo c (Localization.Away (b : S)))
    (hw : FrMap (IsScalarTower.toAlgHom c.F S (Localization.Away (b : S))) y w)
    (u : FrPt Xo c (Localization.Away b)) (hu : FrMap α v u) : FrMap θ u w := by
  have hα' : ∀ s : S₁, α (algebraMap S₁ _ s) = algebraMap S₁ _ s := fun s => RingHom.congr_fun hα s
  have hun : IsUnit (IsScalarTower.toAlgHom c.F S (Localization.Away (b : S)) h) := by
    have h1 : IsUnit (algebraMap S₁ (Localization.Away h₁) h₁) :=
      IsLocalization.Away.algebraMap_isUnit _
    have h2 := (h1.map α).map θ
    rw [hα', hθ, hh] at h2
    exact h2
  obtain ⟨ν, hν⟩ := exists_lift_away h _ hun
  have e : ν.comp κ = θ.comp α := by
    refine away_algHom_ext _ _ _ fun s => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hκ, hα', hθ]
    exact AlgHom.congr_fun hν (s : S)
  have m1 : FrMap ν z w := cancel _ ν hz (by rw [hν]; exact hw)
  have m2 : FrMap (θ.comp α) v w := by rw [← e]; exact trans _ _ hv m1
  exact cancel _ θ hu m2
end GlobalTheory.Frames.TestDescent
