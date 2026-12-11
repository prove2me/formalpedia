-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P93.lemma_2_11
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T23:15:10.701326+00:00
-- url     : https://prove2.me/submissions/c8fdc831-b696-4a62-ac4f-18ce7cce5db5

import Definitions.hex_cf.hex_cd.Def_QAlgorithms_Papers_Independent_Intakethird100_P93

universe u

namespace QAlgorithms.Papers.Independent.Intakethird100.P93


variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

variable (C : CrossedModule G H)

theorem lemma_2_11 {X : Type u} [TopologicalSpace X] (B : Bispace C X)
    (K : Subgroup G) (L : Subgroup H) (S : Set X)
    (hsub : IsCrossedSubmodule C K L) (hred : IsReduction C B K L S) :
    ∃ e : ExtensionSpace B.right K S ≃ₜ X,
      (∀ x g, e (extensionClass B.right K S x g) = B.right.act x.val g) ∧
      (∀ x g k, e (extensionClass B.right K S x (g * k)) =
        B.right.act (e (extensionClass B.right K S x g)) k) ∧
      (∀ x g, B.psi (e (extensionClass B.right K S x g)) =
        B.psi x.val * C.t g) := by
  obtain ⟨x0, hS⟩ := hred.1
  have hx0S : x0 ∈ S := by rw [hS]; exact ⟨1, by simp [B.right.act_one]⟩
  -- forward map on representatives
  set F : S × G → X := fun z => B.right.act z.1.val z.2 with hF
  have hFrespect : ∀ a b : S × G,
      (∃ k : K, b.1.val = B.right.act a.1.val k.val ∧ b.2 = k.val⁻¹ * a.2) →
      F a = F b := by
    rintro ⟨⟨xa, hxa⟩, ga⟩ ⟨⟨xb, hxb⟩, gb⟩ ⟨k, hk1, hk2⟩
    simp only [hF]
    dsimp only at hk1 hk2
    simp [hk1, hk2, B.right.act_mul]
  -- inverse data: torsor at x0
  obtain ⟨eAct, heAct⟩ := B.torsor.2 x0
  -- map X → ExtensionSpace, continuous
  -- first: X → S × G is NOT continuous in general from torsor alone? eAct.symm : X ≃ₜ G continuous.
  -- Define invMap via Quot.lift on indices: y ↦ class of ⟨⟨x0,·⟩, eAct.symm y⟩ composed... but S-membership:
  -- Given y, base point is ⟨x0,_⟩ fixed; representative (⟨x0,hx0S⟩, eAct.symm y). Continuous in y.
  set Ginv : X → ExtensionSpace B.right K S :=
    fun y => extensionClass B.right K S ⟨x0, hx0S⟩ (eAct.symm y) with hGinv
  have hGcont : Continuous Ginv := by
    apply Continuous.comp (continuous_quot_mk (r := fun a b : S × G => ∃ k : K,
      b.1.val = B.right.act a.1.val k.val ∧ b.2 = k.val⁻¹ * a.2))
    exact continuous_const.prodMk eAct.symm.continuous
  -- descended forward
  set Fq : ExtensionSpace B.right K S → X := Quot.lift F hFrespect with hFq
  have hFq_class : ∀ x g, Fq (extensionClass B.right K S x g) = B.right.act x.val g := fun x g => rfl
  have hFcont : Continuous Fq := by
    have hcontF : Continuous F := by
      exact B.right.continuous_act.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    exact continuous_quot_lift hFrespect hcontF
  refine ⟨{ toFun := Fq, invFun := Ginv,
            left_inv := ?_, right_inv := ?_, continuous_toFun := hFcont, continuous_invFun := hGcont },
          ?_, ?_, ?_⟩
  · -- left_inv: Ginv (Fq [x,g]) = [x,g]
    intro q
    induction q using Quot.inductionOn with
    | _ a =>
      obtain ⟨⟨xa, hxa⟩, ga⟩ := a
      show Ginv (Fq (extensionClass B.right K S ⟨xa, hxa⟩ ga)) =
        extensionClass B.right K S ⟨xa, hxa⟩ ga
      rw [hFq_class]
      -- Ginv (xa • ga) = class (x0, eAct.symm (xa • ga)); relate xa = x0 • u where u = eAct.symm xa
      set u : G := eAct.symm xa with hu
      have hxa_eq : xa = B.right.act x0 u := by
        rw [← heAct]; exact (Homeomorph.apply_symm_apply eAct xa).symm
      have hsymm : eAct.symm (B.right.act xa ga) = u * ga := by
        have harg : B.right.act xa ga = B.right.act x0 (u * ga) := by
          conv_lhs => rw [hxa_eq]
          rw [B.right.act_mul]
        have := congrArg eAct.symm harg
        rw [← heAct] at this
        simpa using this
      rw [hGinv]
      -- LHS class (x0, u*ga), RHS class (xa, ga) = class (x0•u, ga)
      -- relation: (xa, ga) ~ (x0, u*ga) via k with val u⁻¹? Check: need b=(x0,u*ga), a=(xa,ga):
      -- b.1.val = act a.1.val k.val??  ExtensionSpace rel: ∃k:K, b.1.val = act a.1.val k, b.2 = k⁻¹ * a.2
      -- That direction uses a as source. For Quot.sound need rel in some order; rel is not symmetric a priori!
      -- Use k := ⟨u⁻¹, ?_⟩ : need x0 = act xa (u⁻¹)  -- true: xa•(u⁻¹) with act_mul... x0•u•u⁻¹ = x0 ✓ provided u⁻¹ ∈ K.
      -- KEY: is u ∈ K? xa ∈ S, x0 ∈ S, S = K-orbit of x0 (hS). So xa = x0 • k₀ for some k₀:K, and torsor freeness gives u = k₀.val.
      obtain ⟨k0, hk0⟩ : ∃ k : K, B.right.act x0 k.val = xa := by
        have : xa ∈ S := hxa
        rw [hS] at this
        exact this
      -- u = k0.val by torsor injectivity: eAct u = xa = eAct k0.val
      have hu_eq : u = k0.val := by
        have h1 : eAct u = xa := by rw [heAct, ← hxa_eq]
        have h2 : eAct k0.val = xa := by rw [heAct]; exact hk0
        exact eAct.injective (h1.trans h2.symm)      -- Now goals: class (x0, u*ga) = class (xa, ga). Use Quot.sound with k := k0⁻¹ (in K):
      -- rel source a=(x0, u*ga), target b=(xa, ga): need b.1.val = act a.1.val (k0⁻¹).val = act x0 k0⁻¹⁻¹? (k0⁻¹).val = (k0.val)⁻¹
      -- act x0 (k0.val)⁻¹ ≠ xa generally. Try k := k0: b.2 = ga = k0⁻¹ * (u*ga) since u=k0.val ✓;
      -- b.1.val = xa = act x0 k0.val ✓. 
      apply Quot.sound
      refine ⟨k0, ?_, ?_⟩
      · exact hk0.symm
      · dsimp only
        rw [hsymm, hu_eq]; group
  · -- right_inv: Fq (Ginv y) = y
    intro y
    show Fq (extensionClass B.right K S ⟨x0, hx0S⟩ (eAct.symm y)) = y
    rw [hFq_class, ← heAct]
    exact Homeomorph.apply_symm_apply eAct y
  · intro x g; exact hFq_class x g
  · intro x g k
    show Fq (extensionClass B.right K S x (g * k)) =
      B.right.act (Fq (extensionClass B.right K S x g)) k
    rw [hFq_class, hFq_class, B.right.act_mul]
  · intro x g
    show B.psi (Fq (extensionClass B.right K S x g)) = B.psi x.val * C.t g
    rw [hFq_class, B.equivariant]

theorem solution {X : Type u} [TopologicalSpace X] (B : Bispace C X)
    (K : Subgroup G) (L : Subgroup H) (S : Set X)
    (hsub : IsCrossedSubmodule C K L) (hred : IsReduction C B K L S) :
    ∃ e : ExtensionSpace B.right K S ≃ₜ X,
      (∀ x g, e (extensionClass B.right K S x g) = B.right.act x.val g) ∧
      (∀ x g k, e (extensionClass B.right K S x (g * k)) =
        B.right.act (e (extensionClass B.right K S x g)) k) ∧
      (∀ x g, B.psi (e (extensionClass B.right K S x g)) =
        B.psi x.val * C.t g) :=
  lemma_2_11 C B K L S hsub hred

end QAlgorithms.Papers.Independent.Intakethird100.P93


theorem solution {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (C : QAlgorithms.Papers.Independent.Intakethird100.P93.CrossedModule G H) {X : Type u} [TopologicalSpace X] (B : QAlgorithms.Papers.Independent.Intakethird100.P93.Bispace C X)
    (K : Subgroup G) (L : Subgroup H) (S : Set X)
    (hsub : QAlgorithms.Papers.Independent.Intakethird100.P93.IsCrossedSubmodule C K L) (hred : QAlgorithms.Papers.Independent.Intakethird100.P93.IsReduction C B K L S) :
    ∃ e : QAlgorithms.Papers.Independent.Intakethird100.P93.ExtensionSpace B.right K S ≃ₜ X,
      (∀ x g, e (QAlgorithms.Papers.Independent.Intakethird100.P93.extensionClass B.right K S x g) =
        B.right.act x.val g) ∧
      (∀ x g k, e (QAlgorithms.Papers.Independent.Intakethird100.P93.extensionClass B.right K S x (g * k)) =
        B.right.act (e (QAlgorithms.Papers.Independent.Intakethird100.P93.extensionClass B.right K S x g)) k) ∧
      (∀ x g, B.psi (e (QAlgorithms.Papers.Independent.Intakethird100.P93.extensionClass B.right K S x g)) =
        B.psi x.val * C.t g) :=
  QAlgorithms.Papers.Independent.Intakethird100.P93.lemma_2_11 C B K L S hsub hred
