-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.hc_effaceable
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T23:46:36.825927+00:00
-- url     : https://prove2.me/submissions/136fee33-a24d-46d0-bc59-f8f4c7749c22

import Mathlib
import Definitions.hex_f5.hex_07.Def_WeilConjectures_Etale_FiniteStrataStratificationHeavy2
import Theorems.hex_9c.hex_d2.Thm_WeilConjectures_Etale_EmbedGlobal_exists_epi_genTot_small
import Theorems.hex_42.hex_bb.Thm_WeilConjectures_PoincareDuality_exists_finite_cover_hc_shriekGen_eq_zero
import Theorems.hex_70.hex_01.Thm_WeilConjectures_PoincareDuality_hcMap_shriekGenMap_sigma_eq_zero

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.hc_effaceable`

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

theorem isConstructibleTorsion_shriekGen_of_isAffine {U V : Scheme.{0}} (j : V ⟶ U) [Etale j]
    [IsAffine V] [IsLocallyNoetherian U] (ν : ℕ) :
    IsConstructibleTorsion (shriekGen ℓ j ν) :=
  (isConstructibleTorsion_iso (shriekGenIso ℓ j ν)).2
    (isConstructibleTorsion_shriek_of_isAffine j (isFiniteLocallyConstant_constant V _))

theorem exists_epi_shriekGen_of_isNoetherian {U : Scheme.{0}} [IsNoetherian U]
    (F : SmallEtaleAbelianSheaf U) (hF : IsConstructibleTorsion F)
    (hN : ∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) :
    ∃ (V : Scheme.{0}) (j : V ⟶ U) (_ : Etale j) (ν : ℕ)
      (p : shriekGen ℓ j ν ⟶ F), IsAffine V ∧ IsConstructibleTorsion (shriekGen ℓ j ν) ∧ Epi p := by
  classical
  obtain ⟨S, -, hS⟩ := EmbedGlobal.exists_epi_genTot_small hF
  obtain ⟨ν, hn⟩ := hN
  let e : Fin S.card ≃ S := S.equivFin.symm
  let g : Fin S.card → Scheme.{0} := fun k ↦ (e k).1.V.left
  haveI : ∀ k, IsAffine (g k) := fun k ↦ (e k).1.affine
  let jY : ∐ g ⟶ U := Sigma.desc fun k ↦ (e k).1.V.hom
  haveI hjY : Etale jY := IsZariskiLocalAtSource.sigmaDesc (P := @Etale) fun k ↦ (e k).1.V.prop
  let Y : U.Etale := MorphismProperty.Over.mk ⊤ jY hjY
  let σ : ∀ k, (e k).1.V ⟶ Y := fun k ↦
    MorphismProperty.Over.homMk (Sigma.ι g k) (Sigma.ι_desc _ _) trivial
  have hleft : ∀ {Z : U.Etale} (k : Fin S.card) (u : Z ⟶ (e k).1.V),
      (u ≫ σ k).left = u.left ≫ Sigma.ι g k := fun _ _ ↦ rfl

  have hglue := bijective_restrict_of_disjoint σ (isSheaf_forget F)
    (by
      refine Set.eq_univ_of_forall fun x ↦ ?_
      obtain ⟨⟨k, y⟩, rfl⟩ := (sigmaMk g).surjective x
      exact Set.mem_iUnion.2 ⟨k, y, (sigmaMk_mk g k y).symm⟩)
    (fun k ↦ ⟨fun {Z} u v huv ↦ MorphismProperty.Over.Hom.ext
      ((cancel_mono (Sigma.ι g k)).1
        ((hleft k u).symm.trans ((congrArg (fun φ ↦ φ.left) huv).trans (hleft k v))))⟩)
    (fun k l hkl Z u v huv ↦ isEmpty_of_commSq_sigmaι_of_ne (g := g) (a := u.left) (b := v.left)
      ⟨(hleft k u).symm.trans ((congrArg (fun φ ↦ φ.left) huv).trans (hleft l v))⟩ hkl)
  obtain ⟨s, hs⟩ := hglue.2 (fun k ↦ (e k).1.s)
  have hs' : ∀ k, F.obj.map (σ k).op s = (e k).1.s := fun k ↦ congr_fun hs k
  haveI : NeZero (ℓ ^ (ν + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  have hkill : (ℓ ^ (ν + 1)) • 𝟙 F = 0 := by
    rw [pow_succ, mul_nsmul, hn, smul_zero]
  have hs0 : (ℓ ^ (ν + 1)) • s = 0 := by
    have h := nsmul_hom_apply (𝟙 F) (ℓ ^ (ν + 1)) (op Y) s
    rw [hkill, zero_hom_apply, id_app_apply] at h
    exact h.symm
  have hepi : Epi (gen (V := Y) (N := ℓ ^ (ν + 1)) s hs0) := by
    constructor
    intro Z u v huv
    have h1 : u.hom.app (op Y) s = v.hom.app (op Y) s := by
      have h := (gen_comp u s hs0).symm.trans (huv.trans (gen_comp v s hs0))
      have h' := congrArg (fun φ ↦ φ.hom.app (op Y) (eSec Y (ℓ ^ (ν + 1)))) h
      simpa only [gen_app_eSec] using h'
    have h2 : ∀ k, u.hom.app (op (e k).1.V) (e k).1.s = v.hom.app (op (e k).1.V) (e k).1.s := by
      intro k
      rw [← hs' k, NatTrans.naturality_apply u.hom, NatTrans.naturality_apply v.hom, h1]
    apply (cancel_epi (genTot S)).1
    refine biproduct.hom_ext' _ _ fun a ↦ ?_
    obtain ⟨k, rfl⟩ := e.surjective a
    simp only [genTot, biproduct.ι_desc_assoc, gen_comp, h2 k]
  refine ⟨∐ g, jY, hjY, ν, (shriekGenIso ℓ jY ν).hom ≫ gen (V := Y) (N := ℓ ^ (ν + 1)) s hs0,
    inferInstance, isConstructibleTorsion_shriekGen_of_isAffine ℓ jY ν, ?_⟩
  exact @epi_comp _ _ _ _ _ _ inferInstance _ hepi

section Map

variable {U V W : Scheme.{0}} (j : V ⟶ U) [Etale j] (h : W ⟶ V) [Etale h] (ν : ℕ)

theorem epi_shriekGenMap (hsurj : Function.Surjective h) : Epi (shriekGenMap ℓ j h ν) := by
  have hcov : Sieve.ofArrows (fun _ : PUnit.{1} ↦ shriekGenObj (h ≫ j))
      (fun _ ↦ shriekGenObjHom j h) ∈ Scheme.smallEtaleTopology U (shriekGenObj j) :=
    (Scheme.ofArrows_mem_smallEtaleTopology_iff _).2
      (Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ⟨PUnit.unit, hsurj x⟩)
  have hepi : Epi (gen (V := shriekGenObj (h ≫ j)) (N := ℓ ^ (ν + 1)) (shriekGenSec ℓ j h ν)
      (nsmul_shriekGenSec ℓ j h ν)) := by
    constructor
    intro Z u v huv
    have h1 : u.hom.app _ (shriekGenSec ℓ j h ν) = v.hom.app _ (shriekGenSec ℓ j h ν) := by
      have e := (gen_comp u _ (nsmul_shriekGenSec ℓ j h ν)).symm.trans
        (huv.trans (gen_comp v _ (nsmul_shriekGenSec ℓ j h ν)))
      have e' := congrArg
        (fun φ ↦ φ.hom.app (op (shriekGenObj (h ≫ j))) (eSec (shriekGenObj (h ≫ j)) (ℓ ^ (ν + 1)))) e
      simpa only [gen_app_eSec] using e'
    apply hom_ext_eSec
    refine eq_of_locally Z _ hcov _ _ ?_
    rintro T _ ⟨_, f, _, ⟨_⟩, rfl⟩
    rw [op_comp, Z.obj.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      ← NatTrans.naturality_apply u.hom, ← NatTrans.naturality_apply v.hom]
    exact congrArg _ h1
  unfold shriekGenMap
  exact @epi_comp _ _ _ _ _ _ inferInstance _ (@epi_comp _ _ _ _ _ _ hepi _ inferInstance)

end Map

section Sigma

variable {U V : Scheme.{0}} (j : V ⟶ U) [Etale j] (ν : ℕ) {n : ℕ} (Wk : Fin n → Scheme.{0})
  (hk : ∀ k, Wk k ⟶ V) [∀ k, Etale (hk k)]

omit [∀ k, Etale (hk k)] in
lemma surjective_sigmaDesc (hcov : ⋃ k, Set.range (hk k) = Set.univ) :
    Function.Surjective (Sigma.desc hk) := by
  intro v
  obtain ⟨k, w, rfl⟩ := Set.mem_iUnion.1 (hcov.symm ▸ Set.mem_univ v :
    v ∈ ⋃ k, Set.range (hk k))
  exact ⟨Sigma.ι Wk k w, by rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]⟩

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
  (d : ℕ)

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

variable {K : Type} [Field K] [IsAlgClosed K] (g : Xb ⟶ Spec (.of K)) [IsProper g]

include g in

/-- Linear forms on compactly supported cohomology below the top degree are effaceable -/
theorem _root_.solution [AlgebraicGeometry.IsNoetherian (openCompl i).toScheme] (hℓ : (ℓ : K) ≠ 0)
    (hproj : TraceFormula.Additivity.LocallyProjective K g) (d : ℕ) [SmoothOfRelativeDimension d (jCompl i ≫ g)]
    (hfund : FundamentalLemma ℓ d)
    (F : SmallEtaleAbelianSheaf (openCompl i).toScheme) (hF : IsConstructibleTorsion F)
    (hN : ∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) (r : ℕ) (hr : r < 2 * d)
    (α : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj F) r →+ QlZl ℓ) :
    ∃ (V : Scheme.{0}) (j : V ⟶ (openCompl i).toScheme) (_ : Etale j) (ν : ℕ)
      (p : shriekGen ℓ j ν ⟶ F), IsConstructibleTorsion (shriekGen ℓ j ν) ∧
        Epi p ∧ α.comp (hcMap i p r) = 0 := by
  obtain ⟨V, j, hj, ν, p₀, hV, -, hp₀⟩ := exists_epi_shriekGen_of_isNoetherian ℓ F hF hN
  obtain ⟨n, Wk, hk, hke, hWa, hcov, hz⟩ :=
    exists_finite_cover_hc_shriekGen_eq_zero ℓ i g hℓ hproj d hfund j ν
  haveI := hke
  haveI := hWa
  refine ⟨∐ Wk, Sigma.desc hk ≫ j, inferInstance, ν, shriekGenMap ℓ j (Sigma.desc hk) ν ≫ p₀,
    isConstructibleTorsion_shriekGen_of_isAffine ℓ _ ν,
    @epi_comp _ _ _ _ _ _ (epi_shriekGenMap ℓ j (Sigma.desc hk) ν (surjective_sigmaDesc Wk hk hcov))
      _ hp₀, ?_⟩
  rw [hcMap_comp i (shriekGenMap ℓ j (Sigma.desc hk) ν) p₀ r,
    hcMap_shriekGenMap_sigma_eq_zero ℓ i j ν Wk hk r (fun k ↦ hz k r (by omega)),
    AddMonoidHom.comp_zero, AddMonoidHom.comp_zero]

end Steps

end WeilConjectures.PoincareDuality
end

end
