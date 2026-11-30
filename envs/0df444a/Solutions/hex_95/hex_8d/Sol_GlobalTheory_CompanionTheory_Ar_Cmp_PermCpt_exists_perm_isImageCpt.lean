-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.PermCpt.exists_perm_isImageCpt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:06:23.568141+00:00
-- url     : https://prove2.me/submissions/e7edf793-65b1-4670-8a21-2723957d0589

import Mathlib
import Definitions.hex_04.hex_2e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpPair
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_e0.hex_55.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OpenImmersionCompStructureEqGeneric
import Definitions.hex_7b.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGeneric
import Definitions.hex_c5.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTiesDistinctGeneric
import Theorems.hex_74.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_PermCpt_surjectiveOnStalks_spMap
import Theorems.hex_72.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_PermCpt_isEmbedding_fst
import Theorems.hex_3c.hex_33.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_PermCpt_exists_equiv_of_pts
import Theorems.hex_6c.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_PermCpt_bijective_comp_iso
import Theorems.hex_dc.hex_23.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_PermCpt_exists_perm
import Theorems.hex_32.hex_fd.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_PermCpt_exists_lift
import Theorems.hex_0e.hex_d4.Thm_GlobalTheory_CompanionTheory_Ar_CptInh_nogen
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_5f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_pullback
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial AlgebraicGeometry CategoryTheory NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (IsPullHerm imageZ blockFnField)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.PermCpt
open Limits
namespace GlobalTheory.CompanionTheory.Ar.Cmp.PermCpt
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) (S : Finset ℕ) (n : ℕ) (C : Type) [Fintype C] (M : C → Top.RootModel (CMType H) (D.p + D.q)) (tie : ∀ k, HodgeTie Y S n (M k)), Mono (spMap β) → Function.Injective (fun k => genPt (tie k).A.ξ₀) → (∀ q : Y.X, (∀ q' : Y.X, q' ⤳ q → q' = q) → ∃ k, genPt (tie k).A.ξ₀ = q) → ∀ Φ : Xo.X ≅ Xo.X, Φ.hom ≫ Xo.s = Xo.s → ∃ π : Equiv.Perm C, ∀ k, IsImageCpt Φ (tie k).A (tie (π k)).A := by
  intro E _ _ _ H D l Xo c O _ β Y S n C _ M tie hβ hinj hall Φ hΦ
  have hfin := c.fin
  have hopen := Y.jQ_open
  have hsurj := surjectiveOnStalks_spMap β hβ
  have hfst := isEmbedding_fst Y.s β
  have hlift : ∀ k, ∃ x : Sp (tie k).A.Ω₀ ⟶ Xo.XF c, x ≫ Y.j = (tie k).A.ξ₀ ∧
      spMap (tie k).A.fn ≫ x ≫ pullback.snd _ _ = spMap (tie k).A.cst ∧
      Function.Bijective (Scheme.stalkClosedPointTo x).hom := fun k => by
    have hover : spMap (tie k).A.fn ≫ (tie k).A.ξ₀ ≫ Y.s = spMap ((tie k).A.cst.comp β) := by
      have h1 : (tie k).A.ξ ≫ (tie k).A.f = spMap (tie k).A.fn ≫ (tie k).A.ξ₀ := (tie k).A.fn_over
      rw [← Category.assoc, ← h1, Category.assoc]
      exact (tie k).A.cst_over
    obtain ⟨x, h1, h2, h3⟩ := exists_lift Y.s Y.proj β hβ Y.jQ Y.jQ_dense (tie k).A.ξ₀ (tie k).A.gen₀
      (tie k).A.fn (tie k).A.cst hover
    rw [Y.jQ_over] at h2
    exact ⟨x, h1, h2, h3⟩
  choose x hx hcs hb using hlift
  obtain ⟨r, hr1, hr2⟩ : ∃ r : Xo.XF c ≅ Xo.XF c, r.hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ Φ.hom ∧
      r.hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
    have hΦ' : Φ.inv ≫ Xo.s = Xo.s := by rw [Iso.inv_comp_eq, hΦ]
    let a : Xo.XF c ⟶ Xo.XF c := pullback.lift (pullback.fst _ _ ≫ Φ.hom) (pullback.snd _ _) (by
      rw [Category.assoc, hΦ, pullback.condition])
    let b : Xo.XF c ⟶ Xo.XF c := pullback.lift (pullback.fst _ _ ≫ Φ.inv) (pullback.snd _ _) (by
      rw [Category.assoc, hΦ', pullback.condition])
    have a1 : a ≫ pullback.fst _ _ = pullback.fst _ _ ≫ Φ.hom := pullback.lift_fst _ _ _
    have a2 : a ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
    have b1 : b ≫ pullback.fst _ _ = pullback.fst _ _ ≫ Φ.inv := pullback.lift_fst _ _ _
    have b2 : b ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
    refine ⟨⟨a, b, ?_, ?_⟩, a1, a2⟩
    · refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, b1, reassoc_of% a1, Φ.hom_inv_id, Category.comp_id, Category.id_comp]
      · rw [Category.assoc, b2, a2, Category.id_comp]
    · refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, a1, reassoc_of% b1, Φ.inv_hom_id, Category.comp_id, Category.id_comp]
      · rw [Category.assoc, a2, b2, Category.id_comp]
  have hjemb : IsEmbedding Y.j := by
    have h := hfst.comp Y.jQ.isOpenEmbedding.isEmbedding
    have e : (Y.j : Xo.XF c → Y.X) = pullback.fst Y.s (spMap β) ∘ Y.jQ := by
      funext t
      exact Scheme.Hom.comp_apply _ _ _
    rw [e]
    exact h
  have hpt : ∀ k, Y.j (genPt (x k)) = genPt (tie k).A.ξ₀ := fun k => by
    show Y.j ((x k) _) = (tie k).A.ξ₀ _
    rw [← hx k]
    exact (Scheme.Hom.comp_apply _ _ _).symm
  obtain ⟨π, hπ⟩ := exists_perm Y.j hjemb (fun k => genPt (x k))
    (fun a b hab => hinj (by simpa only [hpt] using hab))
    (fun k q hq => by
      rw [hpt] at hq ⊢
      exact GlobalTheory.CompanionTheory.Ar.CptInh.nogen _ (tie k).A.gen₀ _ hq)
    (fun q hq => by
      obtain ⟨k, hk⟩ := hall q hq
      exact ⟨k, (hpt k).trans hk⟩) r
  refine ⟨π, fun k => ?_⟩
  have hsame : genPt (x k ≫ r.hom) = genPt (x (π k)) := by
    refine Eq.trans ?_ (hπ k).symm
    exact Scheme.Hom.comp_apply _ _ _
  obtain ⟨ψ, hψ⟩ := exists_equiv_of_pts (x k ≫ r.hom) (x (π k)) hsame (bijective_comp_iso r.hom (x k) (hb k)) (hb (π k))
  unfold IsImageCpt
  refine ⟨x k, x (π k), ψ, (hx k).symm, (hx (π k)).symm, ?_, ?_, hcs k, hcs (π k)⟩
  · rw [reassoc_of% hψ, hr1]
  · rw [reassoc_of% hψ, hr2]
end GlobalTheory.CompanionTheory.Ar.Cmp.PermCpt
