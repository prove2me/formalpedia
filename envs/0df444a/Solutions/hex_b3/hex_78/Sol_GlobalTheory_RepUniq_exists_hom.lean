-- Prove2me | solution 1 for GlobalTheory.RepUniq.exists_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:37:00.058202+00:00
-- url     : https://prove2.me/submissions/fce67d29-9f8c-4f99-8321-acdc67a01f56

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_54.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsoOfProjectiveCoordinateRepresentation
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_95.hex_c3.Thm_GlobalTheory_RepUniq_LocCoord_same
import Theorems.hex_38.hex_a3.Thm_GlobalTheory_RepUniq_locCoord_of_secCoord
import Theorems.hex_e8.hex_d3.Thm_GlobalTheory_RepUniq_exists_affine_secCoord
import Theorems.hex_e2.hex_7f.Thm_GlobalTheory_RepUniq_same_of_local
import Theorems.hex_17.hex_ad.Thm_GlobalTheory_RepUniq_exists_spMap
import Theorems.hex_59.hex_20.Thm_GlobalTheory_RepUniq_isoSpec_hom_fromSpec
import Theorems.hex_42.hex_85.Thm_GlobalTheory_RepUniq_eq_of_same

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.RepUniq
open TopologicalSpace GlobalTheory.Cartier GlobalTheory.ProjSpace
variable {σ : Type} {T T' X X' X'' : Scheme.{0}}
variable {M : LB X} {th : σ → M.Sec} {M' : LB X'} {th' : σ → M'.Sec} {M'' : LB X''} {th'' : σ → M''.Sec}
  {x : T ⟶ X} {x' : T ⟶ X'} {x'' : T ⟶ X''}
variable {R : Type} [CommRing R] {I I' : Ideal (MvPolynomial σ R)} {s : X ⟶ Sp R} {s' : X' ⟶ Sp R}
namespace GlobalTheory.RepUniq
theorem _root_.solution (h : ProjRep I s M th) (h' : ProjRep I' s' M' th')
    (hI : ∀ (A : Type) [CommRing A] (β : R →+* A) (v : σ → A), Ideal.span (Set.range v) = ⊤ →
      (∀ F ∈ I, MvPolynomial.eval₂ β v F = 0) → ∀ F ∈ I', MvPolynomial.eval₂ β v F = 0) :
    ∃ e : X ⟶ X', e ≫ s' = s ∧ Same M th (𝟙 X) M' th' e := by
  have loc : ∀ t : X, ∃ W : X.Opens, t ∈ W ∧ ∃ m : W.toScheme ⟶ X', m ≫ s' = W.ι ≫ s ∧
      Same M th W.ι M' th' m := fun t => by
    obtain ⟨W, hW, j, hj, ht, hc⟩ := exists_affine_secCoord h.1 th (𝟙 X) t
    rw [Category.comp_id] at hc
    obtain ⟨β, hβ⟩ := exists_spMap (A := Γ(X, W)) (hW.fromSpec ≫ s)
    obtain ⟨h₁, h₂⟩ := h.2.1 _ β _ _ hβ hc
    obtain ⟨y, ⟨hy, hy'⟩, -⟩ := h'.2.2 _ β _ h₁ (hI _ β _ h₁ h₂)
    refine ⟨W, ht, hW.isoSpec.hom ≫ y, ?_, ?_⟩
    · rw [← isoSpec_hom_fromSpec hW, Category.assoc, Category.assoc]
      exact congrArg (_ ≫ ·) (hy.trans hβ.symm)
    · rw [← isoSpec_hom_fromSpec hW]
      exact ((locCoord_of_secCoord h.1 hc).same (locCoord_of_secCoord h'.1 hy')).comp _
  choose W ht m hm hS using loc
  have hcov : IsOpenCover W := eq_top_iff.2 fun t _ => Opens.mem_iSup.2 ⟨t, ht t⟩
  let 𝒰 := X.openCoverOfIsOpenCover W hcov
  have hc : ∀ a b : X, pullback.fst (W a).ι (W b).ι ≫ m a = pullback.snd (W a).ι (W b).ι ≫ m b := fun a b => by
    refine eq_of_same h' ?_ ?_
    · rw [Category.assoc, Category.assoc, hm, hm, pullback.condition_assoc]
    · have h₁ := ((hS a).comp (pullback.fst (W a).ι (W b).ι)).symm
      rw [pullback.condition] at h₁
      exact h₁.trans ((hS b).comp _)
  have hg : ∀ t : X, (W t).ι ≫ 𝒰.glueMorphisms m hc = m t := fun t => 𝒰.ι_glueMorphisms m hc t
  refine ⟨𝒰.glueMorphisms m hc, Scheme.hom_ext_of_forall _ _ fun t => ⟨W t, ht t, ?_⟩,
    same_of_local fun t => ⟨W t, ht t, ?_⟩⟩
  · rw [← Category.assoc, hg, hm]
  · rw [hg, Category.comp_id]
    exact hS t
end GlobalTheory.RepUniq
