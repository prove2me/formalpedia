-- Prove2me | solution 1 for WeilConjectures.Etale.finite_range_hcMap2_of_constant_h0
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:11:09.114703+00:00
-- url     : https://prove2.me/submissions/f20e9883-36ae-4983-a456-b37325a3d2c1

import Mathlib
import Definitions.hex_39.hex_3c.Def_WeilConjectures_PoincareDuality_FundCurve
import Theorems.hex_33.hex_7e.Thm_WeilConjectures_Etale_compactH2IntegralAffine
import Theorems.hex_da.hex_23.Thm_WeilConjectures_Etale_range_subset_clopen_or_compl_of_constant_h0

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.finite_range_hcMap2_of_constant_h0`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

attribute [local instance] WeilConjectures.PoincareDuality.finite_Lam

section Sigma

variable {U V : Scheme.{0}} (j : V ⟶ U) [Etale j] (ν : ℕ) {n : ℕ} (Wk : Fin n → Scheme.{0})
  (hk : ∀ k, Wk k ⟶ V) [∀ k, Etale (hk k)]

lemma shriekGenMap_eq (W : Scheme.{0}) (h : W ⟶ V) [Etale h] :
    shriekGenMap ℓ j h ν = (shriekGenIso ℓ (h ≫ j) ν).hom ≫
      genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j h) ≫ (shriekGenIso ℓ j ν).inv := rfl

end Sigma

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Hc

variable {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]

lemma hcMap_comp {F G H : SmallEtaleAbelianSheaf (openCompl i).toScheme} (f : F ⟶ G) (g : G ⟶ H)
    (r : ℕ) : hcMap i (f ≫ g) r = (hcMap i g r).comp (hcMap i f r) := by
  ext x
  show x.comp (Ext.mk₀ ((shriek (jCompl i)).map (f ≫ g))) (add_zero r) =
    (x.comp (Ext.mk₀ ((shriek (jCompl i)).map f)) (add_zero r)).comp
      (Ext.mk₀ ((shriek (jCompl i)).map g)) (add_zero r)
  rw [CategoryTheory.Functor.map_comp, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_third_deg_zero]

lemma hcMap_zero (F G : SmallEtaleAbelianSheaf (openCompl i).toScheme) (r : ℕ) :
    hcMap i (0 : F ⟶ G) r = 0 := by
  ext x
  show x.comp (Ext.mk₀ ((shriek (jCompl i)).map (0 : F ⟶ G))) (add_zero r) = 0
  rw [CategoryTheory.Functor.map_zero, Ext.mk₀_zero, Ext.comp_zero]

end Hc

section Dual

variable {Xb Zc : Scheme.{0}}
  (i : Zc ⟶ Xb)
  [IsClosedImmersion i]

end Dual

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section FundCurve

variable {K : Type} [Field K] [IsAlgClosed K] {Xb Zc : Scheme.{0}} (g : Xb ⟶ Spec (.of K))
  (i : Zc ⟶ Xb) [IsClosedImmersion i] [IsProper g]

section Functoriality

set_option backward.isDefEq.respectTransparency false

variable {U V V₁ W : Scheme.{0}} (j : V ⟶ U) [AlgebraicGeometry.Etale j] (h₁ : V₁ ⟶ V)
  [AlgebraicGeometry.Etale h₁] (h₂ : W ⟶ V₁) [AlgebraicGeometry.Etale h₂] (ν : ℕ)

theorem shriekGenMap_comp_eq :
    shriekGenMap ℓ j (h₂ ≫ h₁) ν =
      reassocMap ℓ j h₁ h₂ ν ≫ shriekGenMap ℓ (h₁ ≫ j) h₂ ν ≫ shriekGenMap ℓ j h₁ ν := by
  have key : genHomOf (ℓ ^ (ν + 1)) (reassocObjHom j h₁ h₂) ≫
      genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom (h₁ ≫ j) h₂) ≫
        genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j h₁) =
      genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j (h₂ ≫ h₁)) := by
    rw [genHomOf_comp, genHomOf_comp]
    congr 1
  rw [reassocMap, shriekGenMap_eq, shriekGenMap_eq, shriekGenMap_eq]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% key]

end Functoriality

end FundCurve

end WeilConjectures.PoincareDuality
end

end

section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality
open WeilConjectures.CurveTrace.ParallelComponents (componentOpen componentOpen_clopen componentOpen_connected mem_componentOpen)

namespace WeilConjectures.Etale

private theorem finite_range_comp_and_card_le {A B C : Type*} [Finite B] (f : A → B) (g : B → C) :
    Finite (Set.range (g ∘ f)) ∧ Nat.card (Set.range (g ∘ f)) ≤ Nat.card B := by
  have hs : Set.range (g ∘ f) ⊆ Set.range g := fun _ ⟨x, hx⟩ => ⟨f x, hx⟩
  have hf : (Set.range g).Finite := Set.finite_range g
  have h : Finite (Set.range g) := hf.to_subtype
  exact ⟨(hf.subset hs).to_subtype, (Nat.card_mono hf hs).trans
    (Nat.card_le_card_of_surjective (Set.rangeFactorization g) Set.rangeFactorization_surjective)⟩

/-- Bound on the image in $H^2_c$ when $H^0$ becomes constant -/
theorem _root_.solution
    (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0)
    {Xb Zc : Scheme.{0}} (g : Xb ⟶ Spec (.of K)) [IsProper g]
    (i : Zc ⟶ Xb) [IsClosedImmersion i] [SmoothOfRelativeDimension 1 (jCompl i ≫ g)]
    {V W : Scheme.{0}} [IsAffine V] (j : V ⟶ (openCompl i).toScheme) [Etale j]
    (h : W ⟶ V) [Etale h] (ν : ℕ)
    (hE : ∀ z : Hfin ℓ V ν 0,
      ∃ c : Hfin ℓ (Spec (.of K)) ν 0,
        pullbackFin ℓ h ν 0 z = pullbackFin ℓ (h ≫ j ≫ jCompl i ≫ g) ν 0 c) :
    Finite (Set.range (hcMap i (shriekGenMap ℓ j h ν) 2)) ∧
      Nat.card (Set.range (hcMap i (shriekGenMap ℓ j h ν) 2)) ≤ ℓ ^ (ν + 1) := by
  classical
  let n := ℓ ^ (ν + 1)
  have hn : n ≠ 0 := pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero
  have : NeZero n := ⟨hn⟩
  by_cases hW : Nonempty W
  · let w := hW.some
    have : Smooth (jCompl i ≫ g) := SmoothOfRelativeDimension.smooth 1 _
    have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (j ≫ jCompl i ≫ g)
    have : IsNoetherian V := {}
    let k : _root_.ConnectedComponents V := _root_.ConnectedComponents.mk (h w)
    let C := componentOpen k
    have hw : h w ∈ C := (mem_componentOpen k _).mpr rfl
    have hst : ∀ x : V, IsDomain (V.presheaf.stalk x) := by
      let e : Γ(Spec (.of K), ⊤) ≃+* K := (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv
      have : IsDomain Γ(Spec (.of K), ⊤) := MulEquiv.isDomain K e.toMulEquiv
      have : IsIntegrallyClosed Γ(Spec (.of K), ⊤) := IsIntegrallyClosed.of_equiv e.symm
      exact fun x => (AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk
        (j ≫ jCompl i ≫ g) x).1
    have hC : IsIntegral C.toScheme := CurveCd.isIntegral_of_isConnected hst C
      (componentOpen_connected k)
    have : IsClosedImmersion C.ι := IsClosedImmersion.of_isPreimmersion C.ι (by
      rw [Scheme.Opens.range_ι]
      exact (componentOpen_clopen k).isClosed)
    have : IsAffine C.toScheme := isAffine_of_isAffineHom C.ι
    have : Nontrivial (ToType (Lam.{0} ℓ ν)) := by
      have hn1 : 1 < n := one_lt_pow₀ (Fact.out : ℓ.Prime).one_lt (by omega)
      let : Fact (1 < n) := ⟨hn1⟩
      change Nontrivial (ULift.{1} (ZMod n))
      infer_instance
    have hE' : ∀ z : Hfin ℓ V ν 0, ∃ c : Hfin ℓ (Spec (.of K)) ν 0,
        pullbackFin ℓ h ν 0 z = pullbackFin ℓ (h ≫ (j ≫ jCompl i ≫ g)) ν 0 c := hE
    have hsub : Set.range h ⊆ (C : Set V) := by
      rcases range_subset_clopen_or_compl_of_constant_h0 (j ≫ jCompl i ≫ g) h (Lam.{0} ℓ ν)
        hE' (componentOpen_clopen k) with H | H
      · exact H
      · exact (H ⟨w, rfl⟩ hw).elim
    have H : Set.range h ⊆ Set.range C.ι := by rwa [Scheme.Opens.range_ι]
    let q := IsOpenImmersion.lift C.ι h H
    have hq : q ≫ C.ι = h := IsOpenImmersion.lift_fac _ _ _
    have : Etale (q ≫ C.ι) := by rw [hq]; infer_instance
    have : Etale q := Etale.of_comp q C.ι
    obtain ⟨E⟩ := compactH2IntegralAffine ℓ hℓ g i (C.ι ≫ j) ν
    let F := (shriek (jCompl i)).obj (shriekGen ℓ (C.ι ≫ j) ν)
    let E' : F.H 2 ≃+ ZMod n :=
      (hIso ((shriek (jCompl i)).mapIso (shriekGenIso ℓ (C.ι ≫ j) ν)) 2).trans E
    have : Finite (F.H 2) := Finite.of_equiv (ZMod n) E'.symm.toEquiv
    have transfer (m : W ⟶ V) [Etale m] (hm : m = h) (bb :
        Finite (Set.range (hcMap i (shriekGenMap ℓ j m ν) 2)) ∧
          Nat.card (Set.range (hcMap i (shriekGenMap ℓ j m ν) 2)) ≤ n) :
        Finite (Set.range (hcMap i (shriekGenMap ℓ j h ν) 2)) ∧
          Nat.card (Set.range (hcMap i (shriekGenMap ℓ j h ν) 2)) ≤ n := by
      subst m
      exact bb
    apply transfer (q ≫ C.ι) hq
    rw [shriekGenMap_comp_eq, hcMap_comp, hcMap_comp]
    let f₁ := hcMap i (reassocMap ℓ j C.ι q ν) 2
    let f₂ := hcMap i (shriekGenMap ℓ (C.ι ≫ j) q ν) 2
    let f₃ := hcMap i (shriekGenMap ℓ j C.ι ν) 2
    have hb := finite_range_comp_and_card_le (f₂ ∘ f₁) f₃
    have hc : Nat.card (F.H 2) = n := (Nat.card_congr E'.toEquiv).trans (Nat.card_zmod n)
    exact ⟨hb.1, hb.2.trans_eq hc⟩
  · have : IsEmpty W := not_nonempty_iff.mp hW
    have hF := (((shriek (h ≫ j)).map_isZero (ShriekFin.isZero_of_isEmpty_scheme
      (const W (Lam.{0} ℓ ν))))).of_iso (shriekGenIso ℓ (h ≫ j) ν)
    have hz : shriekGenMap ℓ j h ν = 0 := hF.eq_of_src _ _
    rw [hz, hcMap_zero]
    change Finite (Set.range fun _ : _ => (0 : _)) ∧
      Nat.card (Set.range fun _ : _ => (0 : _)) ≤ n
    rw [Set.range_const]
    refine ⟨(Set.finite_singleton _).to_subtype, ?_⟩
    change ({0} : Set _).ncard ≤ n
    rw [Set.ncard_singleton]
    exact Nat.one_le_iff_ne_zero.mpr hn

end WeilConjectures.Etale
end

end
