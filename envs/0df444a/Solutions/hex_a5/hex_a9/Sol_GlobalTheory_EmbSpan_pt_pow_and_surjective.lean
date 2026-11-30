-- Prove2me | solution 1 for GlobalTheory.EmbSpan.pt_pow_and_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:42:19.773211+00:00
-- url     : https://prove2.me/submissions/6f78cbe0-79de-43a0-b220-e8aee5f267b2

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Definitions.hex_a3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ThetaGrpActsLinearly
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecMInvariantEqBotOrUnivAtGeometricPoint
import Definitions.hex_65.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SpanEqTopOfFunctionals
import Definitions.hex_10.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EmbeddingSectionsSpanGeometricFibre
import Theorems.hex_ea.hex_7d.Thm_GlobalTheory_GeomPointSections_exists_totalIso
import Theorems.hex_70.hex_52.Thm_GlobalTheory_VVRank_surjective_mulT
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_3f.hex_da.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_down
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_e7.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_genPull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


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
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.EmbSpan
open ReciprocityTheory.ChartRestriction.G.Out
namespace GlobalTheory.EmbSpan
theorem _root_.solution (hL : Laws) {S S' : Scheme.{0}} [IsLocallyNoetherian S'] (P : PolAV S) (f : S' ⟶ S)
    (n : ℕ) (hn : 1 ≤ n) : (∀ θ : ThetaGrp P.A P.L n (Over.mk f), θ.pt ^ n = 1) ∧
      Surjective (mulT P.A (Over.mk f) n).left := by
  obtain ⟨P', g, hg, -, hmul, hiso⟩ := hL.polBaseChange S S' f P
  obtain ⟨w, hw⟩ := LBIso.symm hiso
  have hw' := (isGen_iff w).1 hw
  obtain ⟨h, k, hk, -, hs, hf, -⟩ := GeomPointSections.exists_totalIso hg hmul
  let Φ : ∀ T : Over S', (T ⟶ P'.A) →* (Over.mk (T.hom ≫ f) ⟶ P.A) := fun T =>
    MonoidHom.mk' (toBase hg.w) (hmul T)
  have c' : (fst (baseOver S') P'.A).left = (baseOver S' ⊗ P'.A).hom :=
    (Category.comp_id _).symm.trans (Over.w (fst (baseOver S') P'.A))
  let H : Over.mk ((baseOver S' ⊗ P'.A).hom ≫ f) ⟶ Over.mk f ⊗ P.A := Over.homMk h (by
    have e := Over.w (fst (Over.mk f) P.A)
    exact (congrArg (h ≫ ·) e.symm).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ f) (hf.trans c'))))
  have Hs : H ≫ snd (Over.mk f) P.A = Φ _ (snd (baseOver S') P'.A) := Over.OverMorphism.ext hs.symm
  constructor
  · intro θ
    have sq : θ.pt.left ≫ P.A.hom = 𝟙 S' ≫ f := (Over.w θ.pt).trans (Category.id_comp f).symm
    let x' : baseOver S' ⟶ P'.A := Over.homMk (hg.lift _ _ sq) (hg.lift_snd _ _ _)
    have ex : x'.left ≫ g = θ.pt.left := hg.lift_fst _ _ _
    have e₀ : H ≫ fst (Over.mk f) P.A ≫ θ.pt = Φ _ (fst (baseOver S') P'.A ≫ x') :=
      Over.OverMorphism.ext ((Category.assoc h _ _).symm.trans ((congrArg₂ (· ≫ ·) hf ex.symm).trans
        (Category.assoc _ _ _).symm))
    have e₁ : H ≫ translPt P.A θ.pt = Φ _ (translPt P'.A x') := by
      refine (MonObj.comp_mul H (fst (Over.mk f) P.A ≫ θ.pt) (snd (Over.mk f) P.A)).trans
        (Eq.trans ?_ (map_mul (Φ _) (fst (baseOver S') P'.A ≫ x') (snd (baseOver S') P'.A)).symm)
      rw [e₀, Hs]
    have e₂ : h ≫ (translPt P.A θ.pt).left = (translPt P'.A x').left ≫ g := congrArg (fun q => q.left) e₁
    obtain ⟨t₁, h₁⟩ := KerPow.HasGen.pull (L := P.L)
      (φ := ![(snd (Over.mk f) P.A).left, (translPt P.A θ.pt).left]) (ε := ![(n : ℤ), -n]) ⟨θ.φ, θ.isGen⟩ h
      (φ' := fun i => ![(snd (baseOver S') P'.A).left, (translPt P'.A x').left] i ≫ g)
      (fun i => by fin_cases i; exacts [hs.symm, e₂])
    obtain ⟨t₂, h₂⟩ := exists_down hw' P.isLB P'.isLB t₁ h₁
    have hx : x' ^ n = 1 := (hL.kerPow S' P' n hn _ x').1 fun _ =>
      ⟨⊤, trivial, _, LB.isGen_genPull _ t₂ h₂ _⟩
    let j : Over.mk ((baseOver S').hom ≫ f) ⟶ Over.mk f := Over.homMk (𝟙 S') rfl
    have ej : j ≫ θ.pt = Φ _ x' := Over.OverMorphism.ext ((Category.id_comp _).trans ex.symm)
    have : j ≫ θ.pt ^ n = j ≫ 1 := by
      rw [MonObj.comp_pow, ej, ← map_pow, hx, map_one, MonObj.comp_one]
    exact Over.OverMorphism.ext ((Category.id_comp _).symm.trans
      ((congrArg (fun q => q.left) this).trans (Category.id_comp _)))
  · have s₁ := VVRank.surjective_mulT P'.A n (hL.mulN S' P' n hn).2.2.1 (baseOver S')
    have s₂ : Surjective h := by
      have : Surjective (k ≫ h) := by rw [hk]; infer_instance
      exact Surjective.of_comp k h
    have t₁ : (mulT P.A (Over.mk f) n).left ≫ (fst (Over.mk f) P.A).left = (fst (Over.mk f) P.A).left :=
      congrArg (fun q => q.left) (lift_fst (fst (Over.mk f) P.A) (snd (Over.mk f) P.A ^ n))
    have t₂ : (mulT P.A (Over.mk f) n).left ≫ (snd (Over.mk f) P.A).left = (snd (Over.mk f) P.A ^ n).left :=
      congrArg (fun q => q.left) (lift_snd (fst (Over.mk f) P.A) (snd (Over.mk f) P.A ^ n))
    have t₁' : (mulT P'.A (baseOver S') n).left ≫ (fst (baseOver S') P'.A).left = (fst (baseOver S') P'.A).left :=
      congrArg (fun q => q.left) (lift_fst (fst (baseOver S') P'.A) (snd (baseOver S') P'.A ^ n))
    have t₂' : (mulT P'.A (baseOver S') n).left ≫ (snd (baseOver S') P'.A).left =
        (snd (baseOver S') P'.A ^ n).left :=
      congrArg (fun q => q.left) (lift_snd (fst (baseOver S') P'.A) (snd (baseOver S') P'.A ^ n))
    have e₁ : H ≫ snd (Over.mk f) P.A ^ n = Φ _ (snd (baseOver S') P'.A ^ n) := by
      rw [MonObj.comp_pow, Hs, map_pow]
    have e₂ : h ≫ (snd (Over.mk f) P.A ^ n).left = (snd (baseOver S') P'.A ^ n).left ≫ g :=
      congrArg (fun q => q.left) e₁
    have ext₁ : ∀ {Z : Scheme.{0}} {r r' : Z ⟶ (Over.mk f ⊗ P.A).left},
        r ≫ (fst (Over.mk f) P.A).left = r' ≫ (fst (Over.mk f) P.A).left →
        r ≫ (snd (Over.mk f) P.A).left = r' ≫ (snd (Over.mk f) P.A).left → r = r' :=
      fun e e' => pullback.hom_ext e e'
    have e : (mulT P'.A (baseOver S') n).left ≫ h = h ≫ (mulT P.A (Over.mk f) n).left := ext₁
      (by rw [Category.assoc, Category.assoc, t₁, hf, t₁'])
      (by rw [Category.assoc, Category.assoc, t₂, ← hs, ← Category.assoc, t₂', e₂])
    have : Surjective (h ≫ (mulT P.A (Over.mk f) n).left) := by rw [← e]; infer_instance
    exact Surjective.of_comp h _
end GlobalTheory.EmbSpan
