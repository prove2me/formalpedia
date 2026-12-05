-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.hcMap_shriekGenMap_sigma_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T23:20:20.244141+00:00
-- url     : https://prove2.me/submissions/c2ee1668-f664-4852-84ac-9de27af3c0b5

import Mathlib
import Theorems.hex_91.hex_89.Thm_WeilConjectures_PoincareDuality_hcMap_eq_zero_of_biproduct

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.hcMap_shriekGenMap_sigma_eq_zero`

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

section Disj

attribute [local instance] WeilConjectures.PoincareDuality.hasFiniteBiproducts_sheafGen

variable {U : Scheme.{0}} (N : ℕ)

theorem isIso_genHomOf_desc {T : U.Etale} {n : ℕ} {Tk : Fin n → U.Etale} (m : ∀ k, Tk k ⟶ T)
    (hcov : ⋃ k, Set.range (m k).left = Set.univ) (hmono : ∀ k, Mono (m k))
    (hdisj : ∀ k l, k ≠ l → ∀ (Y : U.Etale) (a : Y ⟶ Tk k) (b : Y ⟶ Tk l),
      a ≫ m k = b ≫ m l → IsEmpty Y.left) :
    IsIso (biproduct.desc fun k ↦ genHomOf N (m k)) := by
  classical
  have hD := bijective_restrict_of_disjoint m
    (isSheaf_forget (⨁ fun k ↦ genSheaf (Tk k) N)) hcov hmono hdisj
  have hT := bijective_restrict_of_disjoint m (isSheaf_forget (genSheaf T N)) hcov hmono hdisj
  obtain ⟨σ, hσ⟩ := hD.2
    (fun k ↦ (biproduct.ι (fun k ↦ genSheaf (Tk k) N) k).hom.app _ (eSec (Tk k) N))
  have hσ' : ∀ k, (⨁ fun k ↦ genSheaf (Tk k) N).obj.map (m k).op σ =
      (biproduct.ι (fun k ↦ genSheaf (Tk k) N) k).hom.app _ (eSec (Tk k) N) :=
    fun k ↦ congr_fun hσ k
  have hNσ : N • σ = 0 := by
    apply hD.1
    funext k
    refine (map_nsmul (ConcreteCategory.hom
      ((⨁ fun k ↦ genSheaf (Tk k) N).obj.map (m k).op)) N σ).trans ?_
    refine Eq.trans ?_ (map_zero (ConcreteCategory.hom
      ((⨁ fun k ↦ genSheaf (Tk k) N).obj.map (m k).op))).symm
    rw [hσ' k, ← map_nsmul, nsmul_eSec, map_zero]
  obtain ⟨ψ, hψ⟩ : ∃ ψ : genSheaf T N ⟶ ⨁ fun k ↦ genSheaf (Tk k) N,
      ψ.hom.app (op T) (eSec T N) = σ := ⟨gen σ hNσ, gen_app_eSec σ hNσ⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : (⨁ fun k ↦ genSheaf (Tk k) N) ⟶ genSheaf T N,
      φ = biproduct.desc fun k ↦ genHomOf N (m k) := ⟨_, rfl⟩
  have hιφ : ∀ k, biproduct.ι (fun k ↦ genSheaf (Tk k) N) k ≫ φ = genHomOf N (m k) := by
    intro k
    rw [hφ, biproduct.ι_desc]
  have hφσ : φ.hom.app (op T) σ = eSec T N := by
    apply hT.1
    funext k
    show (genSheaf T N).obj.map (m k).op (φ.hom.app (op T) σ) =
      (genSheaf T N).obj.map (m k).op (eSec T N)
    rw [← NatTrans.naturality_apply φ.hom, hσ' k]
    change (biproduct.ι (fun k ↦ genSheaf (Tk k) N) k ≫ φ).hom.app _ (eSec (Tk k) N) = _
    rw [hιφ, genHomOf_app_eSec]
  rw [← hφ]
  refine ⟨ψ, ?_, ?_⟩
  · refine biproduct.hom_ext' _ _ fun k ↦ ?_
    rw [← Category.assoc, hιφ, Category.comp_id]
    apply hom_ext_eSec
    change ψ.hom.app (op (Tk k)) ((genHomOf N (m k)).hom.app (op (Tk k)) (eSec (Tk k) N)) = _
    rw [genHomOf_app_eSec, NatTrans.naturality_apply ψ.hom, hψ, hσ' k]
  · apply hom_ext_eSec
    rw [id_app_apply]
    change φ.hom.app (op T) (ψ.hom.app (op T) (eSec T N)) = eSec T N
    rw [hψ, hφσ]

end Disj

section Sigma

variable {U V : Scheme.{0}} (j : V ⟶ U) [Etale j] (ν : ℕ) {n : ℕ} (Wk : Fin n → Scheme.{0})
  (hk : ∀ k, Wk k ⟶ V) [∀ k, Etale (hk k)]

lemma sigmaObjHom_left {Z : U.Etale} (k : Fin n) (u : Z ⟶ shriekGenObj (hk k ≫ j)) :
    (u ≫ sigmaObjHom j Wk hk k).left = u.left ≫ Sigma.ι Wk k := rfl

lemma isIso_sigma_genHomOf (N : ℕ) :
    IsIso (biproduct.desc fun k ↦ genHomOf N (sigmaObjHom j Wk hk k)) :=
  isIso_genHomOf_desc N _
    (by
      refine Set.eq_univ_of_forall fun x ↦ ?_
      obtain ⟨⟨k, y⟩, rfl⟩ := (sigmaMk Wk).surjective x
      exact Set.mem_iUnion.2 ⟨k, y, (sigmaMk_mk Wk k y).symm⟩)
    (fun k ↦ ⟨fun {Z} u v huv ↦ MorphismProperty.Over.Hom.ext
      ((cancel_mono (Sigma.ι Wk k)).1
        ((sigmaObjHom_left j Wk hk k u).symm.trans
          ((congrArg (fun φ ↦ φ.left) huv).trans (sigmaObjHom_left j Wk hk k v))))⟩)
    (fun k l hkl Z u v huv ↦ isEmpty_of_commSq_sigmaι_of_ne (g := Wk) (a := u.left)
      (b := v.left) ⟨(sigmaObjHom_left j Wk hk k u).symm.trans
        ((congrArg (fun φ ↦ φ.left) huv).trans (sigmaObjHom_left j Wk hk l v))⟩ hkl)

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

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Steps

variable {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]

attribute [local instance] WeilConjectures.PoincareDuality.hasFiniteBiproducts_sheafGen

/-- Vanishing on compactly supported cohomology passes to finite disjoint unions -/
theorem _root_.solution {V : Scheme.{0}} (j : V ⟶ (openCompl i).toScheme)
    [Etale j] (ν : ℕ) {n : ℕ} (Wk : Fin n → Scheme.{0}) (hk : ∀ k, Wk k ⟶ V)
    [∀ k, Etale (hk k)] (r : ℕ) (h : ∀ k, hcMap i (shriekGenMap ℓ j (hk k) ν) r = 0) :
    hcMap i (shriekGenMap ℓ j (Sigma.desc hk) ν) r = 0 := by
  classical
  haveI := isIso_sigma_genHomOf j Wk hk (ℓ ^ (ν + 1))
  have hmk : ∀ k, sigmaObjHom j Wk hk k ≫ shriekGenObjHom j (Sigma.desc hk) =
      shriekGenObjHom j (hk k) := fun k ↦ MorphismProperty.Over.Hom.ext (Sigma.ι_desc _ _)
  have hB : hcMap i ((biproduct.desc fun k ↦ genHomOf (ℓ ^ (ν + 1)) (sigmaObjHom j Wk hk k)) ≫
      genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j (Sigma.desc hk)) ≫
        (shriekGenIso ℓ j ν).inv) r = 0 := by
    refine hcMap_eq_zero_of_biproduct i _ r fun k ↦ ?_
    have e : biproduct.ι (fun k ↦ TorsionColim.genSheaf (shriekGenObj (hk k ≫ j)) (ℓ ^ (ν + 1))) k ≫
        (biproduct.desc fun k ↦ genHomOf (ℓ ^ (ν + 1)) (sigmaObjHom j Wk hk k)) ≫
          genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j (Sigma.desc hk)) ≫ (shriekGenIso ℓ j ν).inv =
        (shriekGenIso ℓ (hk k ≫ j) ν).inv ≫ shriekGenMap ℓ j (hk k) ν := by
      rw [shriekGenMap_eq, Iso.inv_hom_id_assoc, biproduct.ι_desc_assoc, ← Category.assoc,
        genHomOf_comp, hmk]
      rfl
    rw [e]
    exact (hcMap_comp i _ _ r).trans (by rw [h k, AddMonoidHom.zero_comp])
  obtain ⟨ψ, -, hψ⟩ := (isIso_sigma_genHomOf j Wk hk (ℓ ^ (ν + 1))).out
  have hB' : hcMap i (ψ ≫ (biproduct.desc fun k ↦ genHomOf (ℓ ^ (ν + 1)) (sigmaObjHom j Wk hk k)) ≫
        genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j (Sigma.desc hk)) ≫
          (shriekGenIso ℓ j ν).inv) r = 0 :=
    (hcMap_comp i ψ _ r).trans
      ((congrArg (fun φ ↦ φ.comp (hcMap i ψ r)) hB).trans (AddMonoidHom.zero_comp _))
  have key : ψ ≫ (biproduct.desc fun k ↦ genHomOf (ℓ ^ (ν + 1)) (sigmaObjHom j Wk hk k)) ≫
        genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j (Sigma.desc hk)) ≫ (shriekGenIso ℓ j ν).inv =
      genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j (Sigma.desc hk)) ≫ (shriekGenIso ℓ j ν).inv := by
    rw [← Category.assoc]
    exact (congrArg (fun x ↦ x ≫ genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j (Sigma.desc hk)) ≫
      (shriekGenIso ℓ j ν).inv) hψ).trans (Category.id_comp _)
  have hG : hcMap i (genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j (Sigma.desc hk)) ≫
      (shriekGenIso ℓ j ν).inv) r = 0 :=
    (congrArg (fun x ↦ hcMap i x r) key).symm.trans hB'
  exact (hcMap_comp i (shriekGenIso ℓ (Sigma.desc hk ≫ j) ν).hom
    (genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j (Sigma.desc hk)) ≫ (shriekGenIso ℓ j ν).inv) r).trans
    ((congrArg (fun φ ↦ φ.comp (hcMap i (shriekGenIso ℓ (Sigma.desc hk ≫ j) ν).hom r)) hG).trans
      (AddMonoidHom.zero_comp _))

variable {K : Type} [Field K] [IsAlgClosed K] (g : Xb ⟶ Spec (.of K)) [IsProper g]

end Steps

end WeilConjectures.PoincareDuality
end

end
