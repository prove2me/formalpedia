-- Prove2me | solution 1 for GlobalTheory.KSUniq.existsUnique_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:39:43.614204+00:00
-- url     : https://prove2.me/submissions/dd1c1f76-6960-4725-baaa-fa57b043adb4

import Mathlib
import Definitions.hex_34.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_InvariantVectorFieldsBasisVerticalDerivations
import Definitions.hex_53.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueCoeffAffine
import Theorems.hex_95.hex_67.Thm_GlobalTheory_InvFieldBasis_existsUnique_coeff
import Theorems.hex_57.hex_06.Thm_GlobalTheory_InvFieldBasis_existsUnique_coeff_affine
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_InvFieldBasis_existsUnique_coeff_alg
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
open GlobalTheory.InvFieldBasis hiding existsUnique_coeff_alg existsUnique_coeff_affine existsUnique_coeff
noncomputable section
namespace GlobalTheory.KSUniq
variable {K : Type} [Field K] {G : Over (Sp K)} [GrpObj G] {n : ℕ}
variable {C : Type} [CommRing C] [Algebra K C]
private theorem resG_resG_divisor {Y : Scheme.{0}} {O O₁ O₂ : Y.Opens} (h₁ : O₁ ≤ O) (h₂ : O₂ ≤ O₁)
    (s : Γ(Y, O)) : resG Y h₂ (resG Y h₁ s) = resG Y (h₂.trans h₁) s := by
  rw [resG, resG, resG, ← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl
private theorem rsT_eq_resG_of_le {Y : Scheme.{0}} {O₀ : Y.Opens} (s : Γ(Y, O₀)) {O : Y.Opens} (h : O ≤ O₀) :
    rsT s O = resG Y h s := by
  rw [rsT, dif_pos h]
private theorem resG_self_eq {Y : Scheme.{0}} {O : Y.Opens} (h : O ≤ O) (s : Γ(Y, O)) :
    resG Y h s = s := by
  simp [resG]
private theorem resG_pbT_eq_pbT_of_le {Z Y : Scheme.{0}} (y : Z ⟶ Y) {O₀ : Y.Opens} (s : Γ(Y, O₀))
    {O O' : Z.Opens} (h : O' ≤ O) (hO : O ≤ y ⁻¹ᵁ O₀) : resG Z h (pbT y s O) = pbT y s O' := by
  rw [pbT, pbT, dif_pos hO, dif_pos (h.trans hO), ← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
private theorem pbT_app_presheaf_map_eqToHom_eq {Z Y T' : Scheme.{0}} (F : ∀ O : Z.Opens, Γ(Z, O) → Γ(Z, O)) (m' : Z ⟶ Y)
    (y : T' ⟶ Z) {O O' : Y.Opens} (h : O' = O) (f : Γ(Y, O)) (V : T'.Opens) :
    pbT y (F (m' ⁻¹ᵁ O') ((m'.app O').hom ((Y.presheaf.map (eqToHom h).op).hom f))) V =
      pbT y (F (m' ⁻¹ᵁ O) ((m'.app O).hom f)) V := by
  subst h
  simp
private theorem resG_app_presheaf_map_eqToHom_eq_app {Z Y : Scheme.{0}} (F : Z ⟶ Y) {O O' : Y.Opens} (h : O' = O)
    (hh : F ⁻¹ᵁ O ≤ F ⁻¹ᵁ O') (f : Γ(Y, O)) :
    resG Z hh ((F.app O').hom ((Y.presheaf.map (eqToHom h).op).hom f)) = (F.app O).hom f := by
  subst h
  rw [resG_self_eq]
  simp
private theorem appIso_inv_app_eq_resG_of_isOpenImmersion {Y Z : Scheme.{0}} (q : Z ⟶ Y) [IsOpenImmersion q] (W : Y.Opens)
    (h : q ''ᵁ (q ⁻¹ᵁ W) ≤ W) (f : Γ(Y, W)) :
    (q.appIso (q ⁻¹ᵁ W)).inv.hom ((q.app W).hom f) = resG Y h f := by
  refine (asIso (q.app (q ''ᵁ (q ⁻¹ᵁ W)))).commRingCatIsoToRingEquiv.injective ?_
  change (q.app _).hom ((q.appIso (q ⁻¹ᵁ W)).inv.hom ((q.app W).hom f)) =
    (q.app _).hom ((Y.presheaf.map (homOfLE h).op).hom f)
  have h1 := congrArg (fun φ => φ.hom ((q.app W).hom f)) (Scheme.Hom.appIso_inv_app q (q ⁻¹ᵁ W))
  have h2 := congrArg (fun φ => φ.hom f) (q.naturality (homOfLE h).op)
  simp only [CommRingCat.comp_apply] at h1 h2
  rw [h1]
  erw [h2]
  exact congrArg (fun i => (Z.presheaf.map i).hom ((q.app W).hom f)) (Subsingleton.elim _ _)
end GlobalTheory.KSUniq
end
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct ContDiff
open GlobalTheory.KS GlobalTheory.TangentOrigin GlobalTheory.SqZero GlobalTheory.LieBaseChange
open ReciprocityTheory.ChartRestriction.G.Chart (sp fstD pushR pullR fB)
open TrivSqZeroExt (inl inr)
open GlobalTheory.InvFieldBasis hiding existsUnique_coeff_alg existsUnique_coeff_affine existsUnique_coeff
noncomputable section
open GlobalTheory GlobalTheory.KSUniq
variable {K : Type} [Field K] {G : Over (Sp K)} [GrpObj G] {n : ℕ}
variable {C : Type} [CommRing C] [Algebra K C]
namespace GlobalTheory.KSUniq
theorem _root_.solution {A₀ : Over (Sp K)} [GrpObj A₀] {g : ℕ} {v : Fin g → (epsR K ⟶ A₀)}
    {dd : Fin g → ∀ O : A₀.left.Opens, Γ(A₀.left, O) → Γ(A₀.left, O)} (hs : Smooth A₀.hom) (hv : IsLieBasis v)
    (hd : ∀ a, IsInvDer (v a) (dd a)) {S : Scheme.{0}} (x₀ : Sp K ⟶ S) {X : Scheme.{0}} (p : X ⟶ S) (m : A₀.left ⟶ X)
    (H : IsPullback m A₀.hom p x₀) {U : S.Opens} (hU : IsAffineOpen U) {T : Scheme.{0}} (y : T ⟶ A₀.left)
    (W₀ : X.Opens) (hW₀ : W₀ ≤ p ⁻¹ᵁ U) (d : ∀ W : X.Opens, Γ(X, W) → Γ(T, (y ≫ m) ⁻¹ᵁ W))
    (hadd : ∀ W, W ≤ W₀ → ∀ f f', d W (f + f') = d W f + d W f')
    (hmul : ∀ W, W ≤ W₀ → ∀ f f', d W (f * f') = ((y ≫ m).app W).hom f * d W f' + ((y ≫ m).app W).hom f' * d W f)
    (hrs : ∀ W W' (h : W' ≤ W), W ≤ W₀ → ∀ f, d W' (resG X h f) = rsT (d W f) ((y ≫ m) ⁻¹ᵁ W'))
    (hbase : ∀ W, W ≤ W₀ → ∀ r : Γ(S, U), d W (pbT p r W) = 0) :
    ∃! c : Fin g → Γ(T, (y ≫ m) ⁻¹ᵁ W₀), ∀ W, W ≤ W₀ → ∀ f,
      d W f = ∑ a, rsT (c a) _ * pbT y (dd a (m ⁻¹ᵁ W) ((m.app W).hom f)) _ := by
  by_cases hx : ⊤ ≤ x₀ ⁻¹ᵁ U
  · obtain ⟨X', p', q, hq, m', x₀', rfl, H', hr, hb⟩ := exists_openImmersion_restrict_pullback_constFn x₀ p A₀.hom m H hU hx
    have hle : ∀ W' : X'.Opens, W' ≤ q ⁻¹ᵁ W₀ → q ''ᵁ W' ≤ W₀ := fun W' h =>
      ((Scheme.Hom.image_le_image_iff q W' _).2 h).trans
        (by rw [Scheme.Hom.image_preimage_eq_opensRange_inf]; exact inf_le_right)
    have hO : ∀ W' : X'.Opens, (y ≫ m') ⁻¹ᵁ W' ≤ (y ≫ m' ≫ q) ⁻¹ᵁ (q ''ᵁ W') := fun W' t ht => by
      show q (m' (y t)) ∈ q ''ᵁ W'
      exact (Scheme.Hom.apply_mem_image_iff q).2 ht
    have K1 : ∀ (W' : X'.Opens) (f : Γ(X', W')), resG T (hO W')
        (((y ≫ m' ≫ q).app (q ''ᵁ W')).hom ((q.appIso W').inv.hom f)) = ((y ≫ m').app W').hom f := by
      intro W' f
      have h1 := congrArg (fun φ => φ.hom f) (Scheme.Hom.appIso_inv_app q W')
      simp only [CommRingCat.comp_apply] at h1
      have h2 : ((y ≫ m' ≫ q).app (q ''ᵁ W')).hom ((q.appIso W').inv.hom f) =
          ((y ≫ m').app (q ⁻¹ᵁ (q ''ᵁ W'))).hom ((q.app (q ''ᵁ W')).hom ((q.appIso W').inv.hom f)) :=
        rfl
      rw [h2, h1]
      exact resG_app_presheaf_map_eqToHom_eq_app (y ≫ m') (q.preimage_image_eq W') _ f
    have K2 : ∀ (W' : X'.Opens) (r : Γ(S, U)), q ''ᵁ W' ≤ p ⁻¹ᵁ U →
        (q.appIso W').inv.hom (constFn p' W' r) = pbT p r (q ''ᵁ W') := by
      intro W' r hW'
      have h1 : (q.appIso W').hom.hom (pbT p r (q ''ᵁ W')) = constFn p' W' r := by
        rw [Scheme.Hom.appIso_hom, CommRingCat.comp_apply, hb _ hW']
        simp only [constFn]
        rw [← CommRingCat.comp_apply]
        erw [Scheme.Hom.appLE_map]
      rw [← h1, ← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]
    let d' : ∀ W' : X'.Opens, Γ(X', W') → Γ(T, (y ≫ m') ⁻¹ᵁ W') := fun W' f =>
      resG T (hO W') (d (q ''ᵁ W') ((q.appIso W').inv.hom f))
    have hL : LocDerK (y ≫ A₀.hom) p' (y ≫ m') (fun _ => 0) (q ⁻¹ᵁ W₀) d' := by
      refine ⟨fun W' hW' f f' => ?_, fun W' hW' f f' => ?_, fun W₁ W₂ h₂ hW₁ f => ?_,
        fun W' hW' r => ?_⟩
      · simp only [d', map_add, hadd _ (hle W' hW')]
      · simp only [d', map_mul, hmul _ (hle W' hW'), map_add, K1]
      · simp only [d']
        have hh : q ''ᵁ W₂ ≤ q ''ᵁ W₁ := (Scheme.Hom.image_le_image_iff q W₂ W₁).2 h₂
        have hi := congrArg (fun φ => φ.hom f) (Scheme.Hom.appIso_inv_naturality q (homOfLE h₂).op)
        simp only [CommRingCat.comp_apply] at hi
        rw [hi]
        erw [hrs _ _ hh (hle W₁ hW₁)]
        rw [rsT_eq_resG_of_le _ ((y ≫ m' ≫ q).preimage_mono hh), rsT_eq_resG_of_le _ ((y ≫ m').preimage_mono h₂),
          resG_resG_divisor, resG_resG_divisor]
      · simp only [d']
        rw [K2 W' r ((hle W' hW').trans hW₀), hbase _ (hle W' hW'), map_zero]
        simp only [constFn, map_zero]
    obtain ⟨c, hc, hu⟩ := GlobalTheory.InvFieldBasis.existsUnique_coeff K A₀ g v dd hs hv hd Γ(S, U) x₀' X' p'
      m' H' T y (q ⁻¹ᵁ W₀) d' hL
    have K3 : ∀ W, W ≤ W₀ → ∀ f : Γ(X, W), d' (q ⁻¹ᵁ W) ((q.app W).hom f) = d W f := by
      intro W hW f
      have hWr : q ''ᵁ (q ⁻¹ᵁ W) ≤ W := by
        rw [Scheme.Hom.image_preimage_eq_opensRange_inf]; exact inf_le_right
      have h1 := appIso_inv_app_eq_resG_of_isOpenImmersion q W hWr f
      simp only [d']
      rw [h1, hrs W _ hWr hW, rsT_eq_resG_of_le _ ((y ≫ m' ≫ q).preimage_mono hWr), resG_resG_divisor]
      exact resG_self_eq _ _
    refine ⟨c, fun W hW f => ?_, fun c' hc' => hu c' fun W' hW' f' => ?_⟩
    · rw [← K3 W hW f, hc _ (q.preimage_mono hW)]
      rfl
    · have h1 := hc' (q ''ᵁ W') (hle W' hW') ((q.appIso W').inv.hom f')
      show resG T (hO W') (d (q ''ᵁ W') ((q.appIso W').inv.hom f')) = _
      rw [h1, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hA : (y ≫ m' ≫ q) ⁻¹ᵁ (q ''ᵁ W') ≤ (y ≫ m' ≫ q) ⁻¹ᵁ W₀ :=
        (y ≫ m' ≫ q).preimage_mono (hle W' hW')
      have hφ : ((m' ≫ q).app (q ''ᵁ W')).hom ((q.appIso W').inv.hom f') =
          (m'.app (q ⁻¹ᵁ (q ''ᵁ W'))).hom
            ((X'.presheaf.map (eqToHom (q.preimage_image_eq W')).op).hom f') := by
        rw [← Scheme.Hom.appIso_inv_app]
        rfl
      rw [map_mul, rsT_eq_resG_of_le (c' a) hA, resG_resG_divisor, resG_pbT_eq_pbT_of_le y (O₀ := (m' ≫ q) ⁻¹ᵁ (q ''ᵁ W')) _
        (hO W') le_rfl]
      congr 1
      · exact (rsT_eq_resG_of_le (c' a) _).symm
      · rw [hφ]
        exact pbT_app_presheaf_map_eqToHom_eq (dd a) m' y (q.preimage_image_eq W') f' _
  · have h0 : (y ≫ m) ⁻¹ᵁ W₀ = ⊥ :=
      eq_bot_iff.2 fun t ht => (false_of_pullback_point_mem_preimage_of_not_univ_le x₀ p A₀.hom m H hx y hW₀ t ht).elim
    have : Subsingleton Γ(T, (y ≫ m) ⁻¹ᵁ W₀) :=
      CommRingCat.subsingleton_of_isTerminal (T.sheaf.isTerminalOfEqEmpty h0)
    refine ⟨0, fun W hW f => ?_, fun _ _ => Subsingleton.elim _ _⟩
    have hW0 : (y ≫ m) ⁻¹ᵁ W = ⊥ := eq_bot_iff.2 fun t ht =>
      (false_of_pullback_point_mem_preimage_of_not_univ_le x₀ p A₀.hom m H hx y (hW.trans hW₀) t ht).elim
    have : Subsingleton Γ(T, (y ≫ m) ⁻¹ᵁ W) :=
      CommRingCat.subsingleton_of_isTerminal (T.sheaf.isTerminalOfEqEmpty hW0)
    exact Subsingleton.elim _ _
end GlobalTheory.KSUniq
