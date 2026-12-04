-- Prove2me | solution 1 for GlobalTheory.Frames.TestDescent.exists_descent_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:06:34.65947+00:00
-- url     : https://prove2.me/submissions/e160a45e-bcc9-4ffc-9ec0-3d864d4106a1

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
import Theorems.hex_99.hex_7c.Thm_GlobalTheory_Frames_TestDescent_eq_of_cover
import Theorems.hex_ce.hex_a8.Thm_GlobalTheory_Frames_TestDescent_exists_away_val
import Theorems.hex_44.hex_83.Thm_GlobalTheory_Frames_TestDescent_frMap_restrict
import Theorems.hex_25.hex_dd.Thm_GlobalTheory_Frames_TestDescent_x_restrict
import Theorems.hex_25.hex_f3.Thm_GlobalTheory_FramedBaseChange_cancel
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_42.hex_00.Thm_GlobalTheory_SqZero_IsAway_cancel
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_97.hex_59.Thm_GlobalTheory_T_exists_framedPoint_baseChange_algebraMap
import Theorems.hex_ae.hex_4f.Thm_GlobalTheory_T_frame_eq_of_baseChange_injective
import Theorems.hex_50.hex_d9.Thm_GlobalTheory_T_framedPoints_glue_principal_cover
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames
noncomputable section
open GlobalTheory GlobalTheory.Frames GlobalTheory.Frames.TestDescent
open GlobalTheory.FramedBaseChange
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.Frames.TestDescent
theorem _root_.solution (hB : Out.SecBaseChangeSt) {S : Type} [CommRing S] [Algebra c.F S]
    (y : FrPt Xo c S) (S₁ : Subalgebra c.F S) (x₁ : Sp S₁ ⟶ Xo.X) (hx₁ : x₁ ≫ Xo.s = sOf c S₁)
    (hx : spMap S₁.val.toRingHom ≫ x₁ = y.x) {n : ℕ} (h : Fin n → S) (h₁ : Fin n → S₁)
    (hh : ∀ i, (h₁ i : S) = h i) (hs : Ideal.span (Set.range h) = ⊤) (hs₁ : Ideal.span (Set.range h₁) = ⊤)
    (κ : ∀ i, Localization.Away (h₁ i) →ₐ[c.F] Localization.Away (h i))
    (hκ : ∀ i (s : S₁), κ i (algebraMap S₁ _ s) = algebraMap S _ (s : S))
    (z : ∀ i, FrPt Xo c (Localization.Away (h i)))
    (hz : ∀ i, FrMap (IsScalarTower.toAlgHom c.F S (Localization.Away (h i))) y (z i))
    (v : ∀ i, FrPt Xo c (Localization.Away (h₁ i)))
    (hvx : ∀ i, (v i).x = spMap (algebraMap S₁ (Localization.Away (h₁ i))) ≫ x₁)
    (hv : ∀ i, FrMap (κ i) (v i) (z i)) :
    ∃ y₁ : FrPt Xo c S₁, FrMap S₁.val y₁ y := by
  obtain ⟨y₁, hy₁x, hy₁⟩ := GlobalTheory.T.framedPoints_glue_principal_cover hB E H Dw l Xo c S₁ x₁ hx₁ n h₁ hs₁ v hvx (by
    intro i j α β hα hβ u hu
    obtain ⟨u', hu'⟩ := GlobalTheory.T.exists_framedPoint_baseChange_algebraMap hB E H Dw l Xo c _ _ β (v j)
    obtain ⟨θ, hθ, hinj⟩ := exists_away_val S₁ (h₁ i * h₁ j)
    obtain ⟨w, hw⟩ := GlobalTheory.T.exists_framedPoint_baseChange_algebraMap hB E H Dw l Xo c _ _
      (IsScalarTower.toAlgHom c.F S (Localization.Away ((h₁ i * h₁ j : S₁) : S))) y
    have a1 := frMap_restrict y S₁ _ _ (hh i) (κ i) (hκ i) _ (hz i) _ (hv i) _ θ hθ α hα w hw u hu
    have b1 := frMap_restrict y S₁ _ _ (hh j) (κ j) (hκ j) _ (hz j) _ (hv j) _ θ hθ β hβ w hw u' hu'
    have a2 := x_restrict x₁ _ _ α hα (hvx i) hu
    have b2 := x_restrict x₁ _ _ β hβ (hvx j) hu'
    have : u = u' := GlobalTheory.T.frame_eq_of_baseChange_injective hB E H Dw l Xo c _ _ θ u u' w hinj (b2.trans a2.symm) a1 b1
    rw [this]
    exact hu')
  obtain ⟨w, hw⟩ := GlobalTheory.T.exists_framedPoint_baseChange_algebraMap hB E H Dw l Xo c _ _ S₁.val y₁
  have : w = y := by
    refine eq_of_cover h hs w y ?_ z (fun i => ?_) hz
    · rw [hw.1, hy₁x, hx]
    · have e : (κ i).comp (IsScalarTower.toAlgHom c.F S₁ (Localization.Away (h₁ i))) =
          (IsScalarTower.toAlgHom c.F S (Localization.Away (h i))).comp S₁.val :=
        AlgHom.ext fun s => hκ i s
      refine cancel _ _ hw ?_
      rw [← e]
      exact trans _ _ (hy₁ i) (hv i)
  subst this
  exact ⟨y₁, hw⟩
end GlobalTheory.Frames.TestDescent
