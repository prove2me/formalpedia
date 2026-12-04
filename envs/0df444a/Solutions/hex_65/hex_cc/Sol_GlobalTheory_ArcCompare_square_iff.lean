-- Prove2me | solution 1 for GlobalTheory.ArcCompare.square_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:36:35.846754+00:00
-- url     : https://prove2.me/submissions/c9798e50-ead4-40f1-8686-48d3fa3105a7

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_75.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ArcFramePointTruncation
import Definitions.hex_f6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArc
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_7c.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArcTheta
import Definitions.hex_cf.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LieIdentityArcWitnessIffStatement
import Definitions.hex_0d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ArcWitnessThetaPullbackStatement
import Definitions.hex_cd.hex_01.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsPullQkIffFractionMapStatement
import Definitions.hex_d5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ArcWitnessTangentPointStatement
import Definitions.hex_ba.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ArcWitnessTangentFamilyStatement
import Definitions.hex_72.hex_93.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsUniqueH0Section
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_d9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_comp
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
import Theorems.hex_88.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_exists_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.ArcQ
open GlobalTheory.IndefiniteRowSideFullHecke.SectionsThroughEpsilonPoints hiding Wit WitBC
open GlobalTheory.ConstTan GlobalTheory.FormalPoint ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj MonObj
namespace GlobalTheory.ArcCompare
theorem _root_.solution {X X₁ X₂ X' : Scheme.{0}} {L : LB X} {L₁ : LB X₁} {L₂ : LB X₂} {L' : LB X'} {F₁ : X₁ ⟶ X}
    {F₂ : X₂ ⟶ X} {G₁ : X' ⟶ X₁} {G₂ : X' ⟶ X₂} (hL : L.IsLB) (hL₁ : L₁.IsLB) (hL' : L'.IsLB)
    (u₁ : LB.Iso L₁ (L.pull F₁)) (v₁ : LB.Iso L' (L₁.pull G₁)) (u₂ : LB.Iso L₂ (L.pull F₂))
    (v₂ : LB.Iso L' (L₂.pull G₂)) (hu : u₁.IsGen) (hv : v₁.IsGen) (e : G₂ ≫ F₂ = G₁ ≫ F₁) :
    (∃ (w₁ : LB.Iso L' (L.pull (G₁ ≫ F₁))) (w₂ : LB.Iso L' (L.pull (G₂ ≫ F₂))),
      HEq w₁ w₂ ∧ Tri u₁ v₁ w₁ ∧ Tri u₂ v₂ w₂) ↔
    ∀ (Z : Scheme.{0}) (f : Z ⟶ X') (z : Z) (j : L.ι) (i : L₁.ι) (i' : L₂.ι) (k : L'.ι), (f ≫ G₁ ≫ F₁) z ∈ L.U j →
      (f ≫ G₁) z ∈ L₁.U i → (f ≫ G₂) z ∈ L₂.U i' → f z ∈ L'.U k →
      gw u₁ (f ≫ G₁) z j i * gw v₁ f z i k = gw u₂ (f ≫ G₂) z j i' * gw v₂ f z i' k := by
  have tr : ∀ {F F' : X' ⟶ X} (_ : F' = F) (w : LB.Iso L' (L.pull F)) (w' : LB.Iso L' (L.pull F')), HEq w w' →
      ∀ (Z : Scheme.{0}) (f : Z ⟶ X') (z : Z) j k, gw w f z j k = gw w' f z j k := by
    intro F F' h w w' hw; subst h; cases hw; intros; rfl
  have ex : ∀ {F F' : X' ⟶ X} (_ : F' = F) (w : LB.Iso L' (L.pull F)), ∃ w' : LB.Iso L' (L.pull F'), HEq w w' := by
    intro F F' h w; subst h; exact ⟨w, HEq.rfl⟩
  have mem : ∀ (x : X') j, F₂ (G₂ x) ∈ L.U j ↔ F₁ (G₁ x) ∈ L.U j := fun x j =>
    iff_of_eq (congrArg (fun q => q x ∈ L.U j) e)
  constructor
  · rintro ⟨w₁, w₂, h, t₁, t₂⟩ Z f z j i i' k hj hi hi' hk
    exact (t₁ Z f z j i k hj hi hk).symm.trans ((tr e _ _ h Z f z j k).trans
      (t₂ Z f z j i' k ((mem _ _).2 hj) hi' hk))
  · intro h
    obtain ⟨w₁, t₁⟩ := exists_comp hL₁ u₁ v₁ ((isGen_iff _).1 hu) ((isGen_iff _).1 hv) hL hL'
    obtain ⟨w₂, hw⟩ := ex e w₁
    refine ⟨w₁, w₂, hw, t₁, fun Z f z j i' k hj hi' hk => ?_⟩
    obtain ⟨i, hi⟩ := exists_chart hL₁ (G₁ (f z))
    exact (tr e _ _ hw Z f z j k).symm.trans ((t₁ Z f z j i k ((mem _ _).1 hj) hi hk).trans
      (h Z f z j i i' k ((mem _ _).1 hj) hi hi' hk))
end GlobalTheory.ArcCompare
