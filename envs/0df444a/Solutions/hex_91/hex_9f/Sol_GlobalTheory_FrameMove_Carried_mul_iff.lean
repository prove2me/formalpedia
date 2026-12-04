-- Prove2me | solution 1 for GlobalTheory.FrameMove.Carried.mul_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:06:03.77735+00:00
-- url     : https://prove2.me/submissions/b609d6ad-e5c9-422e-a72f-23d89cd508a9

import Mathlib
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_e8.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegPFree
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_63.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFibreSimplyTransitive
import Definitions.hex_62.hex_3f.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_CubeMapTripleProductUnique
import Definitions.hex_55.hex_f5.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_CarriedGeneratorUnique
import Definitions.hex_13.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueFramedPointMoveUniversalTriple
import Theorems.hex_f7.hex_64.Thm_GlobalTheory_FrameMove_mem_pullOne
import Theorems.hex_db.hex_39.Thm_GlobalTheory_FrameMove_idx_eq
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_93.hex_60.Thm_GlobalTheory_TorusNil_exists_chart
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FrameMove
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'}
variable {F : X' ⟶ X} {p : Y ⟶ X} {p' : Y' ⟶ X'} {pm : Y' ⟶ Y}
namespace GlobalTheory.FrameMove
namespace Carried
theorem _root_.solution (hL : L.IsLB) (hL' : L'.IsLB) {w : LB.Iso L' (L.pull F)} [IsIso pm]
    (h : pm ≫ p = p' ≫ F) {t t₀ : LB.Sec (pullOne L' p')} {σ σ₀ : LB.Sec (pullOne L p)}
    (c : Carried w pm t σ) (c₀ : Carried w pm t₀ σ₀) {B : Scheme.{0}} {π : Y ⟶ B} {π' : Y' ⟶ B} (hπ : pm ≫ π = π')
    (a : Γ(B, ⊤)) :
    (∀ J, σ.f J = (Y.presheaf.map (homOfLE le_top).op).hom (π.appTop.hom a) * σ₀.f J) ↔
      ∀ I, t.f I = (Y'.presheaf.map (homOfLE le_top).op).hom (π'.appTop.hom a) * t₀.f I := by
  have k : ∀ {Y₁ : Scheme.{0}} (π₁ : Y₁ ⟶ B) (V : Y₁.Opens) (f : Γ(Y₁, V)) (Z : Scheme.{0}) (r : Z ⟶ Y₁) (z : Z),
      r z ∈ V → gs r z V ((Y₁.presheaf.map (homOfLE le_top).op).hom (π₁.appTop.hom a) * f) =
        gs (r ≫ π₁) z ⊤ a * gs r z V f := fun π₁ V f Z r z hz =>
    (gs_mul r z V hz _ _).trans (congrArg (· * _) ((gs_res r z le_top hz _).trans (gs_pull r π₁ z ⊤ trivial a)))
  have e : ∀ y, p (pm y) = F (p' y) := fun y => congrArg (fun g => g y) h
  constructor
  · intro H I
    rw [idx_eq I]
    generalize I 0 = i
    refine fn_ext fun y hy => ?_
    obtain ⟨j, hj⟩ := exists_chart hL (F (p' y))
    have hi := mem_pullOne.1 hy
    have m : (𝟙 Y' ≫ pm) y ∈ (pullOne L p).U (fun _ => j) := mem_pullOne.2 (show p (pm y) ∈ _ from (e y).symm ▸ hj)
    have a₁ := c _ (𝟙 Y') y j i hj hi
    rw [H (fun _ => j), k π _ _ _ _ y m, c₀ _ (𝟙 Y') y j i hj hi, mul_left_comm, Category.assoc, hπ] at a₁
    rw [k π' _ _ _ _ y hy]
    exact ((Units.mul_right_inj _).1 a₁).symm
  · intro H J
    rw [idx_eq J]
    generalize J 0 = j
    refine fn_ext fun y hy => ?_
    obtain ⟨i, hi⟩ := exists_chart hL' (p' (inv pm y))
    have e₁ : pm (inv pm y) = y := congrArg (fun g => g y) (IsIso.inv_hom_id pm)
    have hj : F (p' (inv pm y)) ∈ L.U j := by rw [← e, e₁]; exact mem_pullOne.1 hy
    have a₁ := c _ (inv pm) y j i hj hi
    have a₀ := c₀ _ (inv pm) y j i hj hi
    rw [IsIso.inv_hom_id] at a₁ a₀
    rw [k π _ _ _ _ y hy, a₁, a₀, H (fun _ => i), k π' _ _ _ _ y (mem_pullOne.2 hi), mul_left_comm, ← hπ,
      IsIso.inv_hom_id_assoc, Category.id_comp]
end Carried
end GlobalTheory.FrameMove
