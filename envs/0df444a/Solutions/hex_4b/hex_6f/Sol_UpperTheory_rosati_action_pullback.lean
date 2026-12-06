-- Prove2me | solution 1 for UpperTheory.rosati_action_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:55:11.26906+00:00
-- url     : https://prove2.me/submissions/c291fa0c-1206-40ba-8e56-dc39dabf74c1

import Mathlib
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKerTorusExtension
import Definitions.hex_b9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullbackDegPreStrictLineBundleIso
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Definitions.hex_e0.hex_fa.Def_Development_AutomorphicArithmetic_DivisorFrames_RosatiActionPullback
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_be.hex_e1.Thm_GlobalTheory_ArcPull_mul_push
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_a7.hex_ba.Thm_GlobalTheory_Segre_IsWideProduct_resLE
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_bc.hex_f4.Thm_GlobalTheory_TorusPart_exists_isActPull
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d9.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_chartPull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.NeronCurve GlobalTheory.SS GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TorusPart
private theorem rosatiAdj_pull {S S' : Scheme.{0}} {A : Over S} {A' : Over S'} [GrpObj A] [GrpObj A'] [IsCommMonObj A]
    [IsCommMonObj A'] {f : S' ⟶ S} {Φ : A'.left ⟶ A.left} {L : LB A.left}
    (gp : IsGrpPullback A' A f Φ) {a b : A ⟶ A} {a' b' : A' ⟶ A'}
    (ha : a'.left ≫ Φ = Φ ≫ a.left) (hb : b'.left ≫ Φ = Φ ≫ b.left) (hr : Out.RosatiAdj A L a b) :
    Out.RosatiAdj A' (L.pull Φ) a' b' := by
  let Φ₂ : (A' ⊗ A').left ⟶ (A ⊗ A).left :=
    (lift (ReciprocityTheory.ChartRestriction.G.Geo.Tor.pushPt gp.1.w (fst A' A')) (ReciprocityTheory.ChartRestriction.G.Geo.Tor.pushPt gp.1.w (snd A' A'))).left
  have f₁ : (fst A' A').left ≫ Φ = Φ₂ ≫ (fst A A).left :=
    (congrArg (fun q => q.left) (lift_fst (ReciprocityTheory.ChartRestriction.G.Geo.Tor.pushPt gp.1.w (fst A' A'))
      (ReciprocityTheory.ChartRestriction.G.Geo.Tor.pushPt gp.1.w (snd A' A')))).symm
  have f₂ : (snd A' A').left ≫ Φ = Φ₂ ≫ (snd A A).left :=
    (congrArg (fun q => q.left) (lift_snd (ReciprocityTheory.ChartRestriction.G.Geo.Tor.pushPt gp.1.w (fst A' A'))
      (ReciprocityTheory.ChartRestriction.G.Geo.Tor.pushPt gp.1.w (snd A' A')))).symm
  have f₃ : (fst A' A' ≫ a').left ≫ Φ = Φ₂ ≫ (fst A A ≫ a).left := by
    rw [Over.comp_left, Over.comp_left, Category.assoc, ha, ← Category.assoc, f₁, Category.assoc]
  have f₄ : (snd A' A' ≫ b').left ≫ Φ = Φ₂ ≫ (snd A A ≫ b).left := by
    rw [Over.comp_left, Over.comp_left, Category.assoc, hb, ← Category.assoc, f₂, Category.assoc]
  have hψ : ∀ i, Out.rosatiφ A' a' b' i ≫ Φ = Φ₂ ≫ Out.rosatiφ A a b i := fun i => by
    fin_cases i
    exacts [ArcPull.mul_push gp Φ₂ f₃ f₂, f₃, f₂, ArcPull.mul_push gp Φ₂ f₁ f₄, f₁, f₄]
  have w₂ : Φ₂ ≫ (A ⊗ A).hom = (A' ⊗ A').hom ≫ f := by
    rw [← Over.w (fst A A), ← Category.assoc, ← f₁, Category.assoc, gp.1.w, ← Category.assoc, Over.w]
  intro s
  obtain ⟨U, hU, t, ht⟩ := hr (f s)
  refine ⟨f ⁻¹ᵁ U, hU, ?_⟩
  have le' : (A' ⊗ A').hom ⁻¹ᵁ (f ⁻¹ᵁ U) ≤ Φ₂ ⁻¹ᵁ ((A ⊗ A).hom ⁻¹ᵁ U) := fun y hy =>
    (congrArg (fun q => q y ∈ U) w₂).mpr hy
  have hι : Φ₂.resLE _ _ le' ≫ ((A ⊗ A).hom ⁻¹ᵁ U).ι = ((A' ⊗ A').hom ⁻¹ᵁ (f ⁻¹ᵁ U)).ι ≫ Φ₂ :=
    Scheme.Hom.resLE_comp_ι Φ₂ le'
  refine gen_chartPull (chartPullLinComb L Φ _ _ _ (Φ₂.resLE _ _ le') fun k => ?_) t ht
  rw [Category.assoc, hψ, ← Category.assoc, ← hι, Category.assoc]
end

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.NeronCurve GlobalTheory.SS GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TorusPart
namespace UpperTheory
theorem _root_.solution :
    ∀ (O : Type) [CommRing O] (c : O →+* O) (S S' : Scheme.{0}) (f : S' ⟶ S) (P : Out.PolAV S) (j : OAct O P.A),
        IsRosati c P j → ∃ (P' : Out.PolAV S') (j' : OAct O P'.A) (ψ : P'.A.left ⟶ P.A.left),
          IsActPull j' j f ψ ∧ IsRosati c P' j' := by
  intro O _ c S S' f P j hj
  have hc := P.isAb.comm
  have hc' := (StrictPull.polPull P f).isAb.comm
  let j' : OAct O (StrictPull.polPull P f).A := OAct.pullback f P.A j
  have h : IsActPull j' j f (pullback.fst P.A.hom f) := exists_isActPull f j
  refine ⟨StrictPull.polPull P f, j', pullback.fst P.A.hom f, h, fun a => ?_⟩
  exact rosatiAdj_pull (A' := (StrictPull.polPull P f).A) h.1 (h.2 a) (h.2 (c a)) (hj a)
end UpperTheory
