-- Prove2me | solution 1 for GlobalTheory.EndLoc.formallyUnramified_actRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T18:28:35.567007+00:00
-- url     : https://prove2.me/submissions/f334f417-8a18-4e5a-9a65-4922570cf55a

import Mathlib
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRingActOpOfRingAct
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyHomFixRepTrivial
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_56.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfPullbackQuotientEq
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_91.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormallyUnramifiedAdjointRingActionScheme
import Theorems.hex_af.hex_98.Thm_GlobalTheory_EndLoc_ActUnr_sqMap_fst
import Theorems.hex_37.hex_7b.Thm_GlobalTheory_EndLoc_ActUnr_sqMap_snd
import Theorems.hex_fd.hex_49.Thm_GlobalTheory_EndLoc_ActUnr_isRAct_pullback
import Theorems.hex_42.hex_89.Thm_GlobalTheory_EndLoc_ActUnr_isRAct_conj
import Theorems.hex_51.hex_29.Thm_GlobalTheory_EndLoc_ActUnr_adj_along
import Theorems.hex_24.hex_30.Thm_GlobalTheory_EndLoc_IsRAct_toOAct_act
import Theorems.hex_2e.hex_dc.Thm_GlobalTheory_EndLoc_IsRAct_toRingAct_act
import Theorems.hex_9d.hex_57.Thm_GlobalTheory_NilRigidity_eq_of_pullback_quotient_eq
import Theorems.hex_b7.hex_da.Thm_GlobalTheory_isAbelianScheme_pullback_obj
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EndLoc.IsRAct.toOAct_act
attribute [local simp] GlobalTheory.EndLoc.IsRAct.toRingAct_act
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.EndLoc
open ActUnr
namespace GlobalTheory.EndLoc
theorem _root_.solution : ∀ (S : Scheme.{0}) (A : Over S) [GrpObj A] [IsCommMonObj A] (Q : LB (A ⊗ A).left)
    (O : Type) [Ring O] (bar : O → O) (R : ActRep A Q bar), IsAbelianScheme A → FormallyUnramified R.π := by
  intro S A _ _ Q O _ bar Rp hA
  refine FormallyUnramified.of_hom_ext _ fun R R₀ q hq hsq g₁ g₂ hi hg ↦ ?_
  let f : Spec R ⟶ S := g₁ ≫ Rp.π
  let AT : Over (Spec R) := (Over.pullback f).obj A
  let ψ : AT.left ⟶ A.left := pullback.fst A.hom f
  have hAT : IsGrpPullback AT A f ψ := isGrpPullback_pullback A f
  have hAbT : IsAbelianScheme AT := GlobalTheory.isAbelianScheme_pullback_obj f A hA
  have build : ∀ g : Spec R ⟶ Rp.H, g ≫ Rp.π = f → ∃ (v : O → (AT ⟶ AT)) (χ : AT.left ⟶ Rp.AH.left)
      (φ₂' : (AT ⊗ AT).left ⟶ (A ⊗ A).left),
      IsRAct AT v ∧ IsSquare ψ φ₂' ∧ Adj AT (Q.pull φ₂') bar v ∧ IsGrpPullback AT Rp.AH g χ ∧ χ ≫ Rp.φ = ψ ∧
        ∀ a, (v a).left ≫ χ = χ ≫ (Rp.act a).left := by
    intro g hgf
    have h' : IsGrpPullback ((Over.pullback g).obj Rp.AH) A f (pullback.fst Rp.AH.hom g ≫ Rp.φ) :=
      ((isGrpPullback_pullback Rp.AH g).comp Rp.pb).congr hgf rfl
    obtain ⟨e, he, heφ⟩ := grpPullback_iso hAT h'
    haveI := he
    have hie : e.inv.left ≫ e.hom.left = 𝟙 _ := by rw [← Over.comp_left, e.inv_hom_id, Over.id_left]
    let χ : AT.left ⟶ Rp.AH.left := e.hom.left ≫ pullback.fst Rp.AH.hom g
    let v : O → (AT ⟶ AT) := fun a ↦ e.hom ≫ (Over.pullback g).map (Rp.act a) ≫ e.inv
    have hχφ : χ ≫ Rp.φ = ψ := by simp only [χ, Category.assoc]; exact heφ
    have hw : χ ≫ Rp.AH.hom = AT.hom ≫ g := by
      simp only [χ]
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      congr 1
      exact Over.w e.hom
    have hv : ∀ a, (v a).left ≫ χ = χ ≫ (Rp.act a).left := fun a ↦ by
      have hm : ((Over.pullback g).map (Rp.act a)).left ≫ pullback.fst Rp.AH.hom g =
          pullback.fst Rp.AH.hom g ≫ (Rp.act a).left := pullback.lift_fst _ _ _
      simp only [v, χ, Over.comp_left, Category.assoc]
      rw [reassoc_of% hie, hm]
    have hR : IsRAct AT v := isRAct_conj e _ (isRAct_pullback g Rp.AH Rp.act Rp.isAct)
    refine ⟨v, χ, sqMap hw ≫ Rp.φ₂, hR, ⟨?_, ?_⟩, adj_along hw Rp.act v hv Q Rp.φ₂ bar Rp.adj,
      Rp.pb.cancel ((hAT.congr hgf.symm hχφ.symm)) hw, hχφ, hv⟩
    · rw [Category.assoc, Rp.sq.1, ← Category.assoc, sqMap_fst, Category.assoc, hχφ]
    · rw [Category.assoc, Rp.sq.2, ← Category.assoc, sqMap_snd, Category.assoc, hχφ]
  obtain ⟨v₁, χ₁, φ₂₁, hR₁, hsq₁, hadj₁, hpb₁, hχ₁φ, hχ₁u⟩ := build g₁ rfl
  obtain ⟨v₂, χ₂, -, hR₂, -, -, hpb₂, hχ₂φ, hχ₂u⟩ := build g₂ hg.symm
  let I : Ideal R := RingHom.ker q.hom
  have hI : IsNilpotent I := ⟨2, hsq⟩
  let j : Sp (R ⧸ I) ⟶ Sp R := spMap (Ideal.Quotient.mk I)
  have hj : j ≫ g₁ = j ≫ g₂ := by
    let ε : (R ⧸ I) ≃+* R₀ := RingHom.quotientKerEquivOfSurjective hq
    have hε : Spec.map q = Spec.map (CommRingCat.ofHom ε.toRingHom) ≫ j := by
      rw [← Spec.map_comp]
      congr 1
    haveI : IsIso (CommRingCat.ofHom ε.toRingHom) := ε.toCommRingCatIso.isIso_hom
    rw [hε, Category.assoc, Category.assoc] at hi
    exact (cancel_epi _).1 hi
  have hχ : pullback.fst AT.hom j ≫ χ₁ = pullback.fst AT.hom j ≫ χ₂ := by
    apply Rp.pb.1.hom_ext
    · rw [Category.assoc, Category.assoc, hχ₁φ, hχ₂φ]
    · rw [Category.assoc, Category.assoc, hpb₁.1.w, hpb₂.1.w, pullback.condition_assoc, pullback.condition_assoc, hj]
  have hv : ∀ a, v₁ a = v₂ a := fun a ↦ by
    haveI := hR₁.1 a
    haveI := hR₂.1 a
    refine GlobalTheory.NilRigidity.eq_of_pullback_quotient_eq I hI AT AT hAbT (v₁ a) (v₂ a) ?_
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · rw [show ((Over.pullback j).map (v₁ a)).left ≫ pullback.fst AT.hom j =
          pullback.fst AT.hom j ≫ (v₁ a).left from pullback.lift_fst _ _ _,
        show ((Over.pullback j).map (v₂ a)).left ≫ pullback.fst AT.hom j =
          pullback.fst AT.hom j ≫ (v₂ a).left from pullback.lift_fst _ _ _]
      apply hAT.1.hom_ext
      · calc (pullback.fst AT.hom j ≫ (v₁ a).left) ≫ ψ
            = pullback.fst AT.hom j ≫ (v₁ a).left ≫ χ₁ ≫ Rp.φ := by rw [hχ₁φ, Category.assoc]
          _ = pullback.fst AT.hom j ≫ χ₁ ≫ (Rp.act a).left ≫ Rp.φ := by rw [reassoc_of% (hχ₁u a)]
          _ = pullback.fst AT.hom j ≫ χ₂ ≫ (Rp.act a).left ≫ Rp.φ := by rw [reassoc_of% hχ]
          _ = pullback.fst AT.hom j ≫ (v₂ a).left ≫ χ₂ ≫ Rp.φ := by rw [reassoc_of% (hχ₂u a)]
          _ = (pullback.fst AT.hom j ≫ (v₂ a).left) ≫ ψ := by rw [hχ₂φ, Category.assoc]
      · rw [Category.assoc, Category.assoc, Over.w (v₁ a), Over.w (v₂ a)]
    · rw [show ((Over.pullback j).map (v₁ a)).left ≫ pullback.snd AT.hom j =
          pullback.snd AT.hom j from pullback.lift_snd _ _ _,
        show ((Over.pullback j).map (v₂ a)).left ≫ pullback.snd AT.hom j =
          pullback.snd AT.hom j from pullback.lift_snd _ _ _]
  obtain ⟨g, -, hg'⟩ := Rp.rep (Spec R) f AT ψ φ₂₁ v₁ hAT hsq₁ hR₁ hadj₁
  have e1 := hg' g₁ ⟨rfl, χ₁, hpb₁, hχ₁φ, hχ₁u⟩
  have e2 := hg' g₂ ⟨hg.symm, χ₂, hpb₂, hχ₂φ, fun a ↦ by rw [hv a]; exact hχ₂u a⟩
  rw [e1, e2]
end GlobalTheory.EndLoc
