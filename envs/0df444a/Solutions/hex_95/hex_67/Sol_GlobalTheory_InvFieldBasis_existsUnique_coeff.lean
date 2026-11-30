-- Prove2me | solution 1 for GlobalTheory.InvFieldBasis.existsUnique_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:28:13.32932+00:00
-- url     : https://prove2.me/submissions/cd5542e7-b2f6-4338-8e2b-3cef15899c8c

import Mathlib
import Definitions.hex_53.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsInvDer
import Definitions.hex_0c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LeISupInfPreimage
import Definitions.hex_58.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ConstThickeningFieldStructure
import Definitions.hex_a9.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueInvariantVectorFieldOfTangent
import Definitions.hex_8b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PreimageTranslate
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_34.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_InvariantVectorFieldsBasisVerticalDerivations
import Theorems.hex_57.hex_06.Thm_GlobalTheory_InvFieldBasis_existsUnique_coeff_affine
import Theorems.hex_a9.hex_af.Thm_GlobalTheory_ConstThickening_le_iSup_affine
import Theorems.hex_d3.hex_d8.Thm_GlobalTheory_KS_InvField_constFn_zero
import Theorems.hex_ac.hex_dc.Thm_GlobalTheory_KS_InvField_main
import Theorems.hex_39.hex_34.Thm_GlobalTheory_KS_InvField_pbT_eq_app
import Theorems.hex_c0.hex_2e.Thm_GlobalTheory_KS_InvField_pbT_pbT
import Theorems.hex_67.hex_52.Thm_GlobalTheory_KS_IsCob_add
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply


section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct ContDiff
open GlobalTheory.KS GlobalTheory.TangentOrigin GlobalTheory.SqZero GlobalTheory.LieBaseChange
open ReciprocityTheory.ChartRestriction.G.Chart (sp fstD pushR pullR fB)
open TrivSqZeroExt (inl inr)
noncomputable section
namespace GlobalTheory.InvFieldBasis
variable {K : Type} [Field K] {G : Over (Sp K)} [GrpObj G] {n : ℕ}
variable {C : Type} [CommRing C] [Algebra K C] {B : Type} [CommRing B] [Algebra K B]
private theorem rsT_eq_resG_of_le' {Y : Scheme.{0}} {O₀ O : Y.Opens} (s : Γ(Y, O₀)) (h : O ≤ O₀) :
    rsT s O = resG Y h s := by
  simp [rsT, h]
private theorem rsT_rsT_moduli {Y : Scheme.{0}} {O₀ O₁ O : Y.Opens} (s : Γ(Y, O₀)) (h₁ : O₁ ≤ O₀) (h : O ≤ O₁) :
    rsT (rsT s O₁) O = rsT s O := by
  rw [rsT_eq_resG_of_le' _ h, rsT_eq_resG_of_le' _ h₁, rsT_eq_resG_of_le' _ (h.trans h₁), resG, resG, resG,
    ← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl
private theorem rsT_pbT_of_le_of_le {Z Y : Scheme.{0}} (f : Z ⟶ Y) {O₀ : Y.Opens} {O₁ O : Z.Opens} (s : Γ(Y, O₀))
    (h₁ : O₁ ≤ f ⁻¹ᵁ O₀) (h : O ≤ O₁) : rsT (pbT f s O₁) O = pbT f s O := by
  rw [rsT_eq_resG_of_le' _ h]
  simp only [pbT, dif_pos h₁, dif_pos (h.trans h₁), resG]
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
private theorem pbT_rsT_of_le_preimage_of_le {Z Y : Scheme.{0}} (f : Z ⟶ Y) {O₀ O₁ : Y.Opens} {O : Z.Opens} (s : Γ(Y, O₀))
    (h₁ : O₁ ≤ O₀) (h : O ≤ f ⁻¹ᵁ O₁) : pbT f (rsT s O₁) O = pbT f s O := by
  rw [rsT_eq_resG_of_le' _ h₁]
  simp only [pbT, dif_pos h, dif_pos (h.trans (f.preimage_mono h₁)), resG]
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
private theorem rsT_comp_app_eq_pbT_app {Z Y X : Scheme.{0}} (y : Z ⟶ Y) (m : Y ⟶ X) {W : X.Opens} {V : Z.Opens}
    (h : V ≤ y ⁻¹ᵁ (m ⁻¹ᵁ W)) (f : Γ(X, W)) :
    rsT (((y ≫ m).app W).hom f) V = pbT y ((m.app W).hom f) V := by
  rw [← GlobalTheory.KS.InvField.pbT_eq_app (y ≫ m) f, rsT_pbT_of_le_of_le (y ≫ m) f le_rfl h, ← GlobalTheory.KS.InvField.pbT_eq_app m f,
    GlobalTheory.KS.InvField.pbT_pbT y m le_rfl h f]
private theorem rsT_sum_mul_fintype {Y : Scheme.{0}} {O₀ O : Y.Opens} {J : Type} [Fintype J] (s t : J → Γ(Y, O₀))
    (h : O ≤ O₀) : rsT (∑ a, s a * t a) O = ∑ a, rsT (s a) O * rsT (t a) O := by
  simp only [rsT_eq_resG_of_le' _ h, map_sum, map_mul]
private theorem sheaf_map_eq_rsT {Y : Scheme.{0}} {O₀ O : Y.Opens} (e : O ⟶ O₀) (s : Γ(Y, O₀)) :
    ConcreteCategory.hom (Y.sheaf.obj.map e.op) s = rsT s O := by
  rw [rsT_eq_resG_of_le' _ (leOfHom e)]
  rfl
end GlobalTheory.InvFieldBasis
end
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct ContDiff
open GlobalTheory.KS GlobalTheory.TangentOrigin GlobalTheory.SqZero GlobalTheory.LieBaseChange
open ReciprocityTheory.ChartRestriction.G.Chart (sp fstD pushR pullR fB)
open TrivSqZeroExt (inl inr)
noncomputable section
open GlobalTheory GlobalTheory.InvFieldBasis
variable {K : Type} [Field K] {G : Over (Sp K)} [GrpObj G] {n : ℕ}
variable {C : Type} [CommRing C] [Algebra K C] {B : Type} [CommRing B] [Algebra K B]
namespace GlobalTheory.InvFieldBasis
theorem _root_.solution : ∀ (K : Type) [Field K] (A₀ : Over (Sp K)) [GrpObj A₀] (g : ℕ) (v : Fin g → (epsR K ⟶ A₀)) (dd : Fin g → ∀ O : A₀.left.Opens, Γ(A₀.left, O) → Γ(A₀.left, O)), Smooth A₀.hom → IsLieBasis v → (∀ a, IsInvDer (v a) (dd a)) → ∀ (R : Type) [CommRing R] (x₀ : R →+* K) (X : Scheme.{0}) (p : X ⟶ Sp R) (m : A₀.left ⟶ X), IsPullback m A₀.hom p (spMap x₀) → ∀ (T : Scheme.{0}) (y : T ⟶ A₀.left) (W₀ : X.Opens) (d : ∀ W : X.Opens, Γ(X, W) → Γ(T, (y ≫ m) ⁻¹ᵁ W)), LocDerK (y ≫ A₀.hom) p (y ≫ m) (fun _ => 0) W₀ d → ∃! c : Fin g → Γ(T, (y ≫ m) ⁻¹ᵁ W₀), ∀ W, W ≤ W₀ → ∀ f, d W f = ∑ a, rsT (c a) _ * pbT y (dd a (m ⁻¹ᵁ W) ((m.app W).hom f)) _ := by
  intro K _ A₀ _ g v dd hsm hv hd R _ x₀ X p m H T y W₀ d hD
  classical
  have := hsm
  have hdd : ∀ a (O O' : A₀.left.Opens) (s : Γ(A₀.left, O)), O' ≤ O →
      dd a O' (rsT s O') = rsT (dd a O s) O' :=
    fun a O O' s hO => ((GlobalTheory.KS.InvField.main K A₀ (v a) (hv.1 a)).2 (dd a) (hd a)).2.2.1 O O' s hO
  have hsub : ∀ (Wb Wl : X.Opens) (hl : Wl ≤ Wb) (Vl : T.Opens), Vl ≤ y ⁻¹ᵁ (m ⁻¹ᵁ Wl) → ∀ a (f : Γ(X, Wb)),
      pbT y (dd a (m ⁻¹ᵁ Wl) ((m.app Wl).hom (resG X hl f))) Vl =
        pbT y (dd a (m ⁻¹ᵁ Wb) ((m.app Wb).hom f)) Vl := by
    intro Wb Wl hl Vl hVl a f
    have e1 : (m.app Wl).hom (resG X hl f) = rsT ((m.app Wb).hom f) (m ⁻¹ᵁ Wl) := by
      rw [← rsT_eq_resG_of_le' _ hl, ← GlobalTheory.KS.InvField.pbT_eq_app, ← GlobalTheory.KS.InvField.pbT_eq_app,
        pbT_rsT_of_le_preimage_of_le m f hl le_rfl, rsT_pbT_of_le_of_le m f le_rfl (m.preimage_mono hl)]
    rw [e1, hdd a _ _ _ (m.preimage_mono hl), pbT_rsT_of_le_preimage_of_le y _ (m.preimage_mono hl) hVl]
  have loc : ∀ (W : X.Opens) (V : T.Opens), IsAffineOpen W → W ≤ W₀ → IsAffineOpen V →
      V ≤ y ⁻¹ᵁ (m ⁻¹ᵁ W) →
      ∃! c : Fin g → Γ(T, V), ∀ f, rsT (d W f) V = ∑ a, c a * pbT y (dd a _ ((m.app W).hom f)) V := by
    intro W V hW hW₀ hV hVW
    refine existsUnique_coeff_affine (G := A₀) hv hd x₀ p m H y hW hV hVW (fun f => rsT (d W f) V) ?_ ?_ ?_
    · intro f f'
      simp only [hD.add W hW₀, rsT_eq_resG_of_le' (O₀ := (y ≫ m) ⁻¹ᵁ W) _ hVW, map_add]
    · intro f f'
      simp only [hD.mul W hW₀, rsT_eq_resG_of_le' (O₀ := (y ≫ m) ⁻¹ᵁ W) _ hVW, map_add, map_mul]
      simp only [← rsT_eq_resG_of_le' (O₀ := (y ≫ m) ⁻¹ᵁ W) _ hVW, rsT_comp_app_eq_pbT_app y m hVW]
    · intro r
      simp only [hD.base W hW₀, GlobalTheory.KS.InvField.constFn_zero, rsT_eq_resG_of_le' (O₀ := (y ≫ m) ⁻¹ᵁ W) _ hVW,
        map_zero]
  let P := {pr : X.Opens × T.Opens // IsAffineOpen pr.1 ∧ pr.1 ≤ W₀ ∧ IsAffineOpen pr.2 ∧
    pr.2 ≤ y ⁻¹ᵁ (m ⁻¹ᵁ pr.1)}
  have Cex : ∀ k : P, ∃! c : Fin g → Γ(T, k.1.2), ∀ f,
      rsT (d k.1.1 f) k.1.2 = ∑ a, c a * pbT y (dd a _ ((m.app k.1.1).hom f)) k.1.2 :=
    fun k => loc _ _ k.2.1 k.2.2.1 k.2.2.2.1 k.2.2.2.2
  choose C hC using fun k => (Cex k).exists
  have cov : ∀ (Wb : X.Opens) (Vb : T.Opens), Wb ≤ W₀ → Vb ≤ y ⁻¹ᵁ (m ⁻¹ᵁ Wb) →
      Vb ≤ ⨆ k : {k : P // k.1.1 ≤ Wb ∧ k.1.2 ≤ Vb}, k.1.1.2 := by
    intro Wb Vb hWb hVb t ht
    have hq : m.base (y.base t) ∈ Wb := hVb ht
    obtain ⟨⟨W3, hW3, hW3b⟩, ht3⟩ :=
      (TopologicalSpace.Opens.mem_iSup).mp (GlobalTheory.ConstThickening.le_iSup_affine Wb hq)
    have ht' : t ∈ Vb ⊓ y ⁻¹ᵁ (m ⁻¹ᵁ W3) := ⟨ht, ht3⟩
    obtain ⟨⟨V3, hV3, hV3b⟩, htV3⟩ :=
      (TopologicalSpace.Opens.mem_iSup).mp (GlobalTheory.ConstThickening.le_iSup_affine _ ht')
    exact (TopologicalSpace.Opens.mem_iSup).mpr
      ⟨⟨⟨(W3, V3), hW3, hW3b.trans hWb, hV3, hV3b.trans inf_le_right⟩, hW3b, hV3b.trans inf_le_left⟩, htV3⟩
  have resc : ∀ (k l : P), l.1.1 ≤ k.1.1 → l.1.2 ≤ k.1.2 → ∀ a, rsT (C k a) l.1.2 = C l a := by
    intro k l hW hV
    have hlk : l.1.2 ≤ y ⁻¹ᵁ (m ⁻¹ᵁ k.1.1) := hV.trans k.2.2.2.2
    have e := (loc k.1.1 l.1.2 k.2.1 k.2.2.1 l.2.2.2.1 hlk).unique
      (y₁ := fun a => rsT (C k a) l.1.2) (y₂ := C l) ?_ ?_
    · exact fun a => congrFun e a
    · intro f
      rw [← rsT_rsT_moduli (d k.1.1 f) k.2.2.2.2 hV, hC k f, rsT_sum_mul_fintype _ _ hV]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [rsT_pbT_of_le_of_le y _ k.2.2.2.2 hV]
    · intro f
      have hq : l.1.2 ≤ (y ≫ m) ⁻¹ᵁ l.1.1 := l.2.2.2.2
      rw [← rsT_rsT_moduli (d k.1.1 f) ((y ≫ m).preimage_mono hW) hq, ← hD.res k.1.1 l.1.1 hW k.2.2.1 f,
        hC l (resG X hW f)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hsub k.1.1 l.1.1 hW l.1.2 l.2.2.2.2]
  have U0 : ∀ k : P, k.1.2 ≤ (y ≫ m) ⁻¹ᵁ W₀ := fun k => k.2.2.2.2.trans ((y ≫ m).preimage_mono k.2.2.1)
  have glue : ∀ a, ∃! s : Γ(T, (y ≫ m) ⁻¹ᵁ W₀), ∀ k : P, rsT s k.1.2 = C k a := by
    intro a
    have hcov : (y ≫ m) ⁻¹ᵁ W₀ ≤ ⨆ k : P, k.1.2 :=
      (cov W₀ _ le_rfl le_rfl).trans (iSup_le fun k => le_iSup (fun k : P => k.1.2) k.1)
    have hcomp : TopCat.Presheaf.IsCompatible T.sheaf.obj (fun k : P => k.1.2) (fun k => C k a) := by
      intro k l
      apply T.sheaf.eq_of_locally_eq' (fun j : {j : P // j.1.1 ≤ k.1.1 ⊓ l.1.1 ∧ j.1.2 ≤ k.1.2 ⊓ l.1.2} => j.1.1.2)
        (k.1.2 ⊓ l.1.2) (fun j => homOfLE j.2.2)
        (cov _ _ (inf_le_left.trans k.2.2.1) (fun t ht => ⟨k.2.2.2.2 ht.1, l.2.2.2.2 ht.2⟩))
      intro j
      erw [sheaf_map_eq_rsT, sheaf_map_eq_rsT, sheaf_map_eq_rsT, sheaf_map_eq_rsT]
      rw [rsT_rsT_moduli _ inf_le_left j.2.2, rsT_rsT_moduli _ inf_le_right j.2.2,
        resc k j.1 (j.2.1.trans inf_le_left) (j.2.2.trans inf_le_left),
        resc l j.1 (j.2.1.trans inf_le_right) (j.2.2.trans inf_le_right)]
    obtain ⟨s, hs, hsu⟩ := T.sheaf.existsUnique_gluing' (fun k : P => k.1.2) ((y ≫ m) ⁻¹ᵁ W₀)
      (fun k => homOfLE (U0 k)) hcov (fun k => C k a) hcomp
    refine ⟨s, fun k => ?_, fun s' hs' => hsu s' fun k => ?_⟩
    · exact (rsT_eq_resG_of_le' _ (U0 k)).trans (hs k)
    · exact (rsT_eq_resG_of_le' _ (U0 k)).symm.trans (hs' k)
  choose c hc using fun a => (glue a).exists
  refine ⟨c, fun W hW f => ?_, fun c' hc' => funext fun a => (glue a).unique ?_ (hc a)⟩
  · apply T.sheaf.eq_of_locally_eq' (fun j : {j : P // j.1.1 ≤ W ∧ j.1.2 ≤ (y ≫ m) ⁻¹ᵁ W} => j.1.1.2)
      ((y ≫ m) ⁻¹ᵁ W) (fun j => homOfLE j.2.2) (cov W _ hW le_rfl)
    intro j
    erw [sheaf_map_eq_rsT, sheaf_map_eq_rsT]
    rw [← rsT_rsT_moduli (d W f) ((y ≫ m).preimage_mono j.2.1) j.1.2.2.2.2, ← hD.res W j.1.1.1 j.2.1 hW f,
      hC j.1 (resG X j.2.1 f), rsT_sum_mul_fintype _ _ j.2.2]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [rsT_rsT_moduli _ ((y ≫ m).preimage_mono hW) j.2.2, hc a j.1, hsub W j.1.1.1 j.2.1 j.1.1.2 j.1.2.2.2.2,
      rsT_pbT_of_le_of_le (O₀ := m ⁻¹ᵁ W) (O₁ := (y ≫ m) ⁻¹ᵁ W) y _ le_rfl j.2.2]
  · intro k
    have e := (Cex k).unique (y₁ := fun a => rsT (c' a) k.1.2) (y₂ := C k) ?_ (hC k)
    · exact congrFun e a
    · intro f
      rw [hc' k.1.1 k.2.2.1 f, rsT_sum_mul_fintype (O₀ := (y ≫ m) ⁻¹ᵁ k.1.1) _ _ k.2.2.2.2]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [rsT_rsT_moduli _ ((y ≫ m).preimage_mono k.2.2.1) k.2.2.2.2, rsT_pbT_of_le_of_le (O₀ := m ⁻¹ᵁ k.1.1) (O₁ := (y ≫ m) ⁻¹ᵁ k.1.1) y _ le_rfl k.2.2.2.2]
end GlobalTheory.InvFieldBasis
