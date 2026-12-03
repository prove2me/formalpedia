-- Prove2me | solution 1 for HodgeComputer.Formal.CechDeRham.purityKunneth_openUnion_vanish
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:34:47.536151+00:00
-- url     : https://prove2.me/submissions/c1068300-31b3-4864-9322-1f979a0a5135

import Definitions.hex_f0.hex_97.Def_HodgeComputerFormal_CechDeRham_PurityKunneth
import Theorems.hex_0c.hex_75.Thm_HodgeComputer_Formal_CechDeRham_purityKunneth_openUnion_exc

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace TensorProduct

namespace HodgeComputer.CechDeRham

universe u v

section OpenUnionProof

variable {K : Type u} [CommRing K]

private lemma H_subsingleton_of_qis {A B : KComplex.{u, v} K} (φ : KChainMap A B)
    (hφ : φ.IsQuasiIso) (n : ℤ) (hA : Subsingleton (A.H n)) : Subsingleton (B.H n) :=
  @Equiv.subsingleton _ _ (hφ.equiv n).symm.toEquiv hA

/-- Transporting `Subsingleton` cohomology backward across a quasi-isomorphism. -/
private lemma H_subsingleton_of_qis_symm {A B : KComplex.{u, v} K} (φ : KChainMap A B)
    (hφ : φ.IsQuasiIso) (n : ℤ) (hB : Subsingleton (B.H n)) : Subsingleton (A.H n) :=
  @Equiv.subsingleton _ _ (hφ.equiv n).toEquiv hB

/-- If `H^n(Fib (fibCompMap f g)) = 0`, then `H^n(Fib f) = 0` (octahedral vanishing). -/
private lemma fib_vanish_of_fibCompMap_fib_vanish {A B C : KComplex.{u, v} K}
    (f : KChainMap A B) (g : KChainMap B C) (n : ℤ)
    (h : Subsingleton ((KComplex.fib (KComplex.fibCompMap f g)).H n)) :
    Subsingleton ((KComplex.fib f).H n) := by
  let Φ := KComplex.fibCompMap f g
  refine ⟨fun x₁ x₂ => ?_⟩
  rw [← sub_eq_zero]
  set x := x₁ - x₂
  have hΦz : Φ.mapH n ((KComplex.fibCompIncl f g).mapH n x) = 0 :=
    (KComplex.fibComp_exact_at_mid f g n _).mpr ⟨x, rfl⟩
  obtain ⟨w, hw⟩ := (KComplex.fib_exact_at_A Φ n _).mp hΦz
  have hw0 : w = 0 := Subsingleton.elim _ _
  have hincl0 : (KComplex.fibCompIncl f g).mapH n x = 0 := by rw [← hw, hw0, map_zero]
  have haux : ∀ (m : ℤ) (hm : (n - 1) + 1 = m) (u : (KComplex.fib f).H m),
      (KComplex.fibCompIncl f g).mapH m u = 0 →
      Subsingleton ((KComplex.fib Φ).H m) → u = 0 := by
    intro m hm u hu hsub
    subst hm
    obtain ⟨y, hy⟩ := (KComplex.fibComp_exact_at_left f g (n - 1) u).mp hu
    have hconn0 : KComplex.fibConnecting Φ ((n - 1) + 1)
        ((KComplex.fib g).H_equiv (add_sub_cancel_right (n - 1) 1).symm y) = 0 :=
      Subsingleton.elim _ _
    obtain ⟨z', hz'⟩ := (KComplex.fib_exact_at_B Φ ((n - 1) + 1) _).mp hconn0
    have hcomm : ∀ (i j : ℤ) (hij : i = j) (v : (KComplex.fib (g.comp f)).H i),
        Φ.mapH j ((KComplex.fib (g.comp f)).H_equiv hij v) =
          (KComplex.fib g).H_equiv hij (Φ.mapH i v) := by
      intro i j hij v; subst hij; rfl
    have hH_inv : ∀ (i j : ℤ) (hij : i = j) (v : (KComplex.fib g).H i),
        (KComplex.fib g).H_equiv hij.symm ((KComplex.fib g).H_equiv hij v) = v := by
      intro i j hij v; subst hij; rfl
    have hy_im : Φ.mapH (n - 1)
        ((KComplex.fib (g.comp f)).H_equiv (add_sub_cancel_right (n - 1) 1) z') = y := by
      rw [hcomm ((n - 1) + 1 - 1) (n - 1) (add_sub_cancel_right (n - 1) 1) z', hz']
      exact hH_inv (n - 1) ((n - 1) + 1 - 1) (add_sub_cancel_right (n - 1) 1).symm y
    rw [← hy]
    exact (KComplex.fibComp_exact_at_right f g (n - 1) y).mpr ⟨_, hy_im⟩
  exact haux n (sub_add_cancel n 1) x hincl0 h

private lemma pullbackChainMap_sq_eq {A B₁ B₂ C : Scheme.{u}}
    {sA : A ⟶ Spec (CommRingCat.of K)} {sB₁ : B₁ ⟶ Spec (CommRingCat.of K)}
    {sB₂ : B₂ ⟶ Spec (CommRingCat.of K)} {sC : C ⟶ Spec (CommRingCat.of K)}
    {f₁ : A ⟶ B₁} {g₁ : B₁ ⟶ C} {f₂ : A ⟶ B₂} {g₂ : B₂ ⟶ C}
    (hf₁ : f₁ ≫ sB₁ = sA) (hg₁ : g₁ ≫ sC = sB₁)
    (hf₂ : f₂ ≫ sB₂ = sA) (hg₂ : g₂ ≫ sC = sB₂)
    (hmor : f₁ ≫ g₁ = f₂ ≫ g₂)
    (CovA : FinAffineCover A) (CovB₁ : FinAffineCover B₁) (CovB₂ : FinAffineCover B₂)
    (CovC : FinAffineCover C)
    (ρ₁ : Fin CovA.m → Fin CovB₁.m) (hρ₁ : ∀ i, CovA.open_ i ≤ f₁ ⁻¹ᵁ CovB₁.open_ (ρ₁ i))
    (σ₁ : Fin CovB₁.m → Fin CovC.m) (hσ₁ : ∀ i, CovB₁.open_ i ≤ g₁ ⁻¹ᵁ CovC.open_ (σ₁ i))
    (ρ₂ : Fin CovA.m → Fin CovB₂.m) (hρ₂ : ∀ i, CovA.open_ i ≤ f₂ ⁻¹ᵁ CovB₂.open_ (ρ₂ i))
    (σ₂ : Fin CovB₂.m → Fin CovC.m) (hσ₂ : ∀ i, CovB₂.open_ i ≤ g₂ ⁻¹ᵁ CovC.open_ (σ₂ i))
    (hidx : σ₁ ∘ ρ₁ = σ₂ ∘ ρ₂) :
    (pullbackChainMap hf₁ CovA CovB₁ ρ₁ hρ₁).comp (pullbackChainMap hg₁ CovB₁ CovC σ₁ hσ₁) =
      (pullbackChainMap hf₂ CovA CovB₂ ρ₂ hρ₂).comp (pullbackChainMap hg₂ CovB₂ CovC σ₂ hσ₂) := by
  rw [pullbackChainMap_comp, pullbackChainMap_comp]
  exact pullbackChainMap_congr hmor _ _ CovA CovC hidx _ _

/-- Equality of a `pullbackChainMap` composed with a `refinementMap` and a single `pullbackChainMap`. -/
private lemma pullbackChainMap_comp_refinement {A B : Scheme.{u}}
    {sA : A ⟶ Spec (CommRingCat.of K)} {sB : B ⟶ Spec (CommRingCat.of K)}
    {f : A ⟶ B} (hf : f ≫ sB = sA)
    (CovA : FinAffineCover A) (CovB CovB' : FinAffineCover B)
    (ρ : Fin CovA.m → Fin CovB'.m) (hρ : ∀ i, CovA.open_ i ≤ f ⁻¹ᵁ CovB'.open_ (ρ i))
    (r : Fin CovB'.m → Fin CovB.m) (hr : ∀ i, CovB'.open_ i ≤ CovB.open_ (r i))
    (ρ₀ : Fin CovA.m → Fin CovB.m) (hρ₀ : ∀ i, CovA.open_ i ≤ f ⁻¹ᵁ CovB.open_ (ρ₀ i))
    (hidx : r ∘ ρ = ρ₀) :
    (pullbackChainMap hf CovA CovB' ρ hρ).comp (refinementMap sB CovB CovB' r hr) =
      pullbackChainMap hf CovA CovB ρ₀ hρ₀ := by
  refine (pullbackChainMap_comp hf (Category.id_comp sB) CovA CovB' CovB ρ hρ r
    (fun j => hr j)).trans ?_
  exact pullbackChainMap_congr (Category.comp_id f) _ hf CovA CovB hidx _ hρ₀

lemma openUnion_vanish_of_fibMap_vanish {P W₁₂ : Scheme.{u}} [P.IsSeparated]
    (sP : P ⟶ Spec (CommRingCat.of K)) (W₁ W₂ : P.Opens)
    (j₁ : W₁₂ ⟶ W₁.toScheme) (j₂ : W₁₂ ⟶ W₂.toScheme)
    [IsOpenImmersion j₁] [IsOpenImmersion j₂]
    (hcomm : j₂ ≫ W₂.ι = j₁ ≫ W₁.ι)
    (hrange : (j₁ ≫ W₁.ι).opensRange = W₁ ⊓ W₂)
    (hP : Nonempty (FinAffineCover P))
    (hW : Nonempty (FinAffineCover (W₁ ⊔ W₂).toScheme))
    (CovP : FinAffineCover P) (CovW₁ : FinAffineCover W₁.toScheme)
    (CovW₂ : FinAffineCover W₂.toScheme) (CovW₁₂ : FinAffineCover W₁₂)
    (ρ₁P : Fin CovW₁.m → Fin CovP.m) (hρ₁P : ∀ k, CovW₁.open_ k ≤ W₁.ι ⁻¹ᵁ CovP.open_ (ρ₁P k))
    (ρ₂P : Fin CovW₂.m → Fin CovP.m) (hρ₂P : ∀ k, CovW₂.open_ k ≤ W₂.ι ⁻¹ᵁ CovP.open_ (ρ₂P k))
    (ρ₁₂_1 : Fin CovW₁₂.m → Fin CovW₁.m)
    (hρ₁₂_1 : ∀ k, CovW₁₂.open_ k ≤ j₁ ⁻¹ᵁ CovW₁.open_ (ρ₁₂_1 k))
    (ρ₁₂_2 : Fin CovW₁₂.m → Fin CovW₂.m)
    (hρ₁₂_2 : ∀ k, CovW₁₂.open_ k ≤ j₂ ⁻¹ᵁ CovW₂.open_ (ρ₁₂_2 k))
    (hidx_prod : ρ₂P ∘ ρ₁₂_2 = ρ₁P ∘ ρ₁₂_1)
    (hsq_P : (pullbackChainMap (f := j₂) (sY := W₂.ι ≫ sP)
        (by rw [← Category.assoc, hcomm, Category.assoc]) CovW₁₂ CovW₂ ρ₁₂_2 hρ₁₂_2).comp
      (pullbackChainMap (f := W₂.ι) (sY := sP) rfl CovW₂ CovP ρ₂P hρ₂P) =
      (pullbackChainMap (f := j₁) (sY := W₁.ι ≫ sP) rfl CovW₁₂ CovW₁ ρ₁₂_1 hρ₁₂_1).comp
      (pullbackChainMap (f := W₁.ι) (sY := sP) rfl CovW₁ CovP ρ₁P hρ₁P))
    (n : ℤ)
    (hvan : Subsingleton ((KComplex.fib (KComplex.fibMap
      (pullbackChainMap (f := W₂.ι) (sY := sP) rfl CovW₂ CovP ρ₂P hρ₂P)
      (pullbackChainMap (f := j₁) (sY := W₁.ι ≫ sP) rfl CovW₁₂ CovW₁ ρ₁₂_1 hρ₁₂_1)
      hsq_P)).H n)) :
    Subsingleton (H_dR_support (j := (W₁ ⊔ W₂).ι) (sX := sP) rfl hP hW n) := by
  let p₁ := pullbackChainMap (f := W₁.ι) (sY := sP) rfl CovW₁ CovP ρ₁P hρ₁P
  let p₂ := pullbackChainMap (f := W₂.ι) (sY := sP) rfl CovW₂ CovP ρ₂P hρ₂P
  let p₁₂_1 := pullbackChainMap (f := j₁) (sY := W₁.ι ≫ sP) rfl CovW₁₂ CovW₁ ρ₁₂_1 hρ₁₂_1
  let p₁₂_2 := pullbackChainMap (f := j₂) (sY := W₂.ι ≫ sP)
    (by rw [← Category.assoc, hcomm, Category.assoc]) CovW₁₂ CovW₂ ρ₁₂_2 hρ₁₂_2
  let ψ_P := KComplex.fibMap p₂ p₁₂_1 hsq_P
  -- 3-block covers `{CovW₁₂, CovW₁, CovW₂}` on `W₁ ⊔ W₂`, `W₁`, `W₂`:
  let fam₀ : Fin CovW₁₂.m → P.Opens := fun k => (j₁ ≫ W₁.ι) ''ᵁ CovW₁₂.open_ k
  let fam₁ : Fin CovW₁.m → P.Opens := CovW₁.toAmbient
  let fam₂ : Fin CovW₂.m → P.Opens := CovW₂.toAmbient
  have hfam₀_le : ∀ k, fam₀ k ≤ W₁ ⊓ W₂ := fun k x ⟨y, _, hy⟩ => by
    have : x ∈ (j₁ ≫ W₁.ι).opensRange := ⟨y, hy⟩
    rwa [hrange] at this
  have hfam₀_le₁ : ∀ k, fam₀ k ≤ W₁ := fun k => (hfam₀_le k).trans inf_le_left
  have hfam₀_le₂ : ∀ k, fam₀ k ≤ W₂ := fun k => (hfam₀_le k).trans inf_le_right
  have hfam₀_aff : ∀ k, IsAffineOpen (fam₀ k) := fun k =>
    (j₁ ≫ W₁.ι).isAffineOpen_iff_of_isOpenImmersion.mpr (CovW₁₂.isAffine k)
  let CovW₁' : FinAffineCover W₁.toScheme := FinAffineCover.ofOpensFamily
    (Fin.append fam₀ fam₁)
    (fun k => Fin.addCases (fun a => by rw [Fin.append_left]; exact hfam₀_le₁ a)
      (fun b => by rw [Fin.append_right]; exact CovW₁.toAmbient_le b) k)
    (fun k => Fin.addCases (fun a => by rw [Fin.append_left]; exact hfam₀_aff a)
      (fun b => by rw [Fin.append_right]; exact CovW₁.toAmbient_isAffine b) k)
    (by
      apply Opens.ext; ext x
      change x ∈ ⨆ k, Fin.append fam₀ fam₁ k ↔ x ∈ W₁
      simp only [Opens.mem_iSup]
      constructor
      · rintro ⟨k, hk⟩; revert hk
        refine Fin.addCases (fun a hk => ?_) (fun b hk => ?_) k
        · rw [Fin.append_left] at hk; exact hfam₀_le₁ a hk
        · rw [Fin.append_right] at hk; exact CovW₁.toAmbient_le b hk
      · intro hx
        have h' : x ∈ ⨆ b, fam₁ b := by rw [CovW₁.toAmbient_iSup]; exact hx
        rw [Opens.mem_iSup] at h'; obtain ⟨b, hb⟩ := h'
        exact ⟨Fin.natAdd CovW₁₂.m b, by rw [Fin.append_right]; exact hb⟩)
  let CovW₂' : FinAffineCover W₂.toScheme := FinAffineCover.ofOpensFamily
    (Fin.append fam₀ fam₂)
    (fun k => Fin.addCases (fun a => by rw [Fin.append_left]; exact hfam₀_le₂ a)
      (fun b => by rw [Fin.append_right]; exact CovW₂.toAmbient_le b) k)
    (fun k => Fin.addCases (fun a => by rw [Fin.append_left]; exact hfam₀_aff a)
      (fun b => by rw [Fin.append_right]; exact CovW₂.toAmbient_isAffine b) k)
    (by
      apply Opens.ext; ext x
      change x ∈ ⨆ k, Fin.append fam₀ fam₂ k ↔ x ∈ W₂
      simp only [Opens.mem_iSup]
      constructor
      · rintro ⟨k, hk⟩; revert hk
        refine Fin.addCases (fun a hk => ?_) (fun b hk => ?_) k
        · rw [Fin.append_left] at hk; exact hfam₀_le₂ a hk
        · rw [Fin.append_right] at hk; exact CovW₂.toAmbient_le b hk
      · intro hx
        have h' : x ∈ ⨆ b, fam₂ b := by rw [CovW₂.toAmbient_iSup]; exact hx
        rw [Opens.mem_iSup] at h'; obtain ⟨b, hb⟩ := h'
        exact ⟨Fin.natAdd CovW₁₂.m b, by rw [Fin.append_right]; exact hb⟩)
  let CovW' : FinAffineCover (W₁ ⊔ W₂).toScheme := FinAffineCover.ofOpensFamily
    (Fin.append (Fin.append fam₀ fam₁) fam₂)
    (fun k => Fin.addCases (fun i => by
        rw [Fin.append_left]
        refine (?_ : Fin.append fam₀ fam₁ i ≤ W₁).trans le_sup_left
        refine Fin.addCases (fun a => by rw [Fin.append_left]; exact hfam₀_le₁ a)
          (fun b => by rw [Fin.append_right]; exact CovW₁.toAmbient_le b) i)
      (fun b => by rw [Fin.append_right]; exact (CovW₂.toAmbient_le b).trans le_sup_right) k)
    (fun k => Fin.addCases (fun i => by
        rw [Fin.append_left]
        exact Fin.addCases (fun a => by rw [Fin.append_left]; exact hfam₀_aff a)
          (fun b => by rw [Fin.append_right]; exact CovW₁.toAmbient_isAffine b) i)
      (fun b => by rw [Fin.append_right]; exact CovW₂.toAmbient_isAffine b) k)
    (by
      apply Opens.ext; ext x
      change x ∈ ⨆ k, Fin.append (Fin.append fam₀ fam₁) fam₂ k ↔ x ∈ W₁ ⊔ W₂
      simp only [Opens.mem_iSup, Opens.mem_sup]
      constructor
      · rintro ⟨k, hk⟩; revert hk
        refine Fin.addCases (fun i hk => ?_) (fun b hk => ?_) k
        · rw [Fin.append_left] at hk; revert hk
          refine Fin.addCases (fun a ha => ?_) (fun b hb => ?_) i
          · rw [Fin.append_left] at ha; exact Or.inl (hfam₀_le₁ a ha)
          · rw [Fin.append_right] at hb; exact Or.inl (CovW₁.toAmbient_le b hb)
        · rw [Fin.append_right] at hk; exact Or.inr (CovW₂.toAmbient_le b hk)
      · rintro (hx | hx)
        · have h' : x ∈ ⨆ b, fam₁ b := by rw [CovW₁.toAmbient_iSup]; exact hx
          rw [Opens.mem_iSup] at h'; obtain ⟨b, hb⟩ := h'
          exact ⟨Fin.castAdd CovW₂.m (Fin.natAdd CovW₁₂.m b), by
            rw [Fin.append_left, Fin.append_right]; exact hb⟩
        · have h' : x ∈ ⨆ b, fam₂ b := by rw [CovW₂.toAmbient_iSup]; exact hx
          rw [Opens.mem_iSup] at h'; obtain ⟨b, hb⟩ := h'
          exact ⟨Fin.natAdd (CovW₁₂.m + CovW₁.m) b, by rw [Fin.append_right]; exact hb⟩)
  -- Index maps & inclusion proofs:
  let r₁ : Fin (CovW₁₂.m + CovW₁.m) → Fin CovW₁.m := Fin.append ρ₁₂_1 id
  let r₂ : Fin (CovW₁₂.m + CovW₂.m) → Fin CovW₂.m := Fin.append ρ₁₂_2 id
  let ρW' : Fin ((CovW₁₂.m + CovW₁.m) + CovW₂.m) → Fin CovP.m :=
    Fin.append (Fin.append (ρ₁P ∘ ρ₁₂_1) ρ₁P) ρ₂P
  let i₁ : Fin (CovW₁₂.m + CovW₁.m) → Fin ((CovW₁₂.m + CovW₁.m) + CovW₂.m) :=
    Fin.castAdd CovW₂.m
  let i₂ : Fin (CovW₁₂.m + CovW₂.m) → Fin ((CovW₁₂.m + CovW₁.m) + CovW₂.m) :=
    Fin.append (Fin.castAdd CovW₂.m ∘ Fin.castAdd CovW₁.m) (Fin.natAdd (CovW₁₂.m + CovW₁.m))
  let idx₁ : Fin CovW₁₂.m → Fin (CovW₁₂.m + CovW₁.m) := Fin.castAdd CovW₁.m
  let idx₂ : Fin CovW₁₂.m → Fin (CovW₁₂.m + CovW₂.m) := Fin.castAdd CovW₂.m
  have hr₁ : ∀ k, CovW₁'.open_ k ≤ CovW₁.open_ (r₁ k) := fun k => by
    refine Fin.addCases (fun a x hx => ?_) (fun b x hx => ?_) k
    · change W₁.ι x ∈ Fin.append fam₀ fam₁ (Fin.castAdd CovW₁.m a) at hx
      change x ∈ CovW₁.open_ (Fin.append ρ₁₂_1 id (Fin.castAdd CovW₁.m a))
      rw [Fin.append_left] at hx ⊢
      obtain ⟨y, hy, hxy⟩ := hx
      have hye : j₁ y = x := W₁.ι.isOpenEmbedding.injective hxy
      rw [← hye]
      exact hρ₁₂_1 a hy
    · change W₁.ι x ∈ Fin.append fam₀ fam₁ (Fin.natAdd CovW₁₂.m b) at hx
      change x ∈ CovW₁.open_ (Fin.append ρ₁₂_1 id (Fin.natAdd CovW₁₂.m b))
      rw [Fin.append_right] at hx ⊢
      obtain ⟨y, hy, hxy⟩ := hx
      have hye : y = x := W₁.ι.isOpenEmbedding.injective hxy
      rwa [← hye]
  have hr₂ : ∀ k, CovW₂'.open_ k ≤ CovW₂.open_ (r₂ k) := fun k => by
    refine Fin.addCases (fun a x hx => ?_) (fun b x hx => ?_) k
    · change W₂.ι x ∈ Fin.append fam₀ fam₂ (Fin.castAdd CovW₂.m a) at hx
      change x ∈ CovW₂.open_ (Fin.append ρ₁₂_2 id (Fin.castAdd CovW₂.m a))
      rw [Fin.append_left] at hx ⊢
      obtain ⟨y, hy, hxy⟩ := hx
      have hxy' : W₂.ι (j₂ y) = W₂.ι x := by
        rw [← Scheme.Hom.comp_apply, hcomm]; exact hxy
      have hye : j₂ y = x := W₂.ι.isOpenEmbedding.injective hxy'
      rw [← hye]
      exact hρ₁₂_2 a hy
    · change W₂.ι x ∈ Fin.append fam₀ fam₂ (Fin.natAdd CovW₁₂.m b) at hx
      change x ∈ CovW₂.open_ (Fin.append ρ₁₂_2 id (Fin.natAdd CovW₁₂.m b))
      rw [Fin.append_right] at hx ⊢
      obtain ⟨y, hy, hxy⟩ := hx
      have hye : y = x := W₂.ι.isOpenEmbedding.injective hxy
      rwa [← hye]
  have hρW' : ∀ k, CovW'.open_ k ≤ (W₁ ⊔ W₂).ι ⁻¹ᵁ CovP.open_ (ρW' k) := fun k => by
    refine Fin.addCases (fun a => ?_) (fun b x hx => ?_) k
    · refine Fin.addCases (fun c x hx => ?_) (fun d x hx => ?_) a
      · change (W₁ ⊔ W₂).ι x ∈ Fin.append (Fin.append fam₀ fam₁) fam₂ _ at hx
        rw [Fin.append_left, Fin.append_left] at hx
        change (W₁ ⊔ W₂).ι x ∈ CovP.open_ (Fin.append (Fin.append (ρ₁P ∘ ρ₁₂_1) ρ₁P) ρ₂P _)
        rw [Fin.append_left, Fin.append_left]
        obtain ⟨y, hy, hxy⟩ := hx
        rw [← hxy]
        exact hρ₁P (ρ₁₂_1 c) (hρ₁₂_1 c hy)
      · change (W₁ ⊔ W₂).ι x ∈ Fin.append (Fin.append fam₀ fam₁) fam₂ _ at hx
        rw [Fin.append_left, Fin.append_right] at hx
        change (W₁ ⊔ W₂).ι x ∈ CovP.open_ (Fin.append (Fin.append (ρ₁P ∘ ρ₁₂_1) ρ₁P) ρ₂P _)
        rw [Fin.append_left, Fin.append_right]
        obtain ⟨y, hy, hxy⟩ := hx
        rw [← hxy]
        exact hρ₁P d hy
    · change (W₁ ⊔ W₂).ι x ∈ Fin.append (Fin.append fam₀ fam₁) fam₂ _ at hx
      rw [Fin.append_right] at hx
      change (W₁ ⊔ W₂).ι x ∈ CovP.open_ (Fin.append (Fin.append (ρ₁P ∘ ρ₁₂_1) ρ₁P) ρ₂P _)
      rw [Fin.append_right]
      obtain ⟨y, hy, hxy⟩ := hx
      rw [← hxy]
      exact hρ₂P b hy
  have hi₁ : ∀ k, CovW₁'.open_ k ≤
      (P.homOfLE (le_sup_left : W₁ ≤ W₁ ⊔ W₂)) ⁻¹ᵁ CovW'.open_ (i₁ k) := fun k x hx => by
    change (W₁ ⊔ W₂).ι (P.homOfLE (le_sup_left : W₁ ≤ W₁ ⊔ W₂) x) ∈
      Fin.append (Fin.append fam₀ fam₁) fam₂ (Fin.castAdd CovW₂.m k)
    have hk : Fin.append (Fin.append fam₀ fam₁) fam₂ (Fin.castAdd CovW₂.m k) =
        Fin.append fam₀ fam₁ k := Fin.append_left _ _ k
    rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι, hk]
    exact hx
  have hi₂ : ∀ k, CovW₂'.open_ k ≤
      (P.homOfLE (le_sup_right : W₂ ≤ W₁ ⊔ W₂)) ⁻¹ᵁ CovW'.open_ (i₂ k) := fun k =>
    Fin.addCases (fun a x hx => by
      change (W₁ ⊔ W₂).ι (P.homOfLE (le_sup_right : W₂ ≤ W₁ ⊔ W₂) x) ∈
        Fin.append (Fin.append fam₀ fam₁) fam₂ (i₂ (Fin.castAdd CovW₂.m a))
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
      change W₂.ι x ∈ Fin.append fam₀ fam₂ (Fin.castAdd CovW₂.m a) at hx
      rw [Fin.append_left] at hx
      simpa [i₂, Fin.append_left] using hx)
      (fun b x hx => by
        change (W₁ ⊔ W₂).ι (P.homOfLE (le_sup_right : W₂ ≤ W₁ ⊔ W₂) x) ∈
          Fin.append (Fin.append fam₀ fam₁) fam₂ (i₂ (Fin.natAdd CovW₁₂.m b))
        rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
        change W₂.ι x ∈ Fin.append fam₀ fam₂ (Fin.natAdd CovW₁₂.m b) at hx
        rw [Fin.append_right] at hx
        simpa [i₂, Fin.append_right] using hx) k
  have hidx₁ : ∀ k, CovW₁₂.open_ k ≤ j₁ ⁻¹ᵁ CovW₁'.open_ (idx₁ k) := fun k x hx => by
    change W₁.ι (j₁ x) ∈ Fin.append fam₀ fam₁ (Fin.castAdd CovW₁.m k)
    rw [Fin.append_left]
    exact ⟨x, hx, rfl⟩
  have hidx₂ : ∀ k, CovW₁₂.open_ k ≤ j₂ ⁻¹ᵁ CovW₂'.open_ (idx₂ k) := fun k x hx => by
    change W₂.ι (j₂ x) ∈ Fin.append fam₀ fam₂ (Fin.castAdd CovW₂.m k)
    rw [Fin.append_left, ← Scheme.Hom.comp_apply, hcomm]
    exact ⟨x, hx, rfl⟩
  -- Chain maps on the 3-block covers:
  let fW := pullbackChainMap (f := (W₁ ⊔ W₂).ι) (sY := sP) rfl CovW' CovP ρW' hρW'
  let g₁ := pullbackChainMap (f := P.homOfLE (le_sup_left : W₁ ≤ W₁ ⊔ W₂))
    (sY := (W₁ ⊔ W₂).ι ≫ sP) (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovW₁' CovW' i₁ hi₁
  let g₂ := pullbackChainMap (f := P.homOfLE (le_sup_right : W₂ ≤ W₁ ⊔ W₂))
    (sY := (W₁ ⊔ W₂).ι ≫ sP) (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovW₂' CovW' i₂ hi₂
  let h₁ := pullbackChainMap (f := j₁) (sY := W₁.ι ≫ sP) rfl CovW₁₂ CovW₁' idx₁ hidx₁
  let h₂ := pullbackChainMap (f := j₂) (sY := W₂.ι ≫ sP)
    (by rw [← Category.assoc, hcomm, Category.assoc]) CovW₁₂ CovW₂' idx₂ hidx₂
  let ref₁ := refinementMap (W₁.ι ≫ sP) CovW₁ CovW₁' r₁ hr₁
  let ref₂ := refinementMap (W₂.ι ≫ sP) CovW₂ CovW₂' r₂ hr₂
  -- Five strictly commuting squares (a)-(e):
  have hsq_a : g₁.comp fW = ref₁.comp p₁ :=
    pullbackChainMap_sq_eq _ _ _ _ (by rw [Scheme.homOfLE_ι, Category.id_comp])
      CovW₁' CovW' CovW₁ CovP _ _ _ _ _ _ _ _ (by
        funext k
        refine Fin.addCases (fun c => by
            change ρW' (i₁ (Fin.castAdd CovW₁.m c)) = ρ₁P (r₁ (Fin.castAdd CovW₁.m c))
            simp [ρW', i₁, r₁, Fin.append_left])
          (fun d => by
            change ρW' (i₁ (Fin.natAdd CovW₁₂.m d)) = ρ₁P (r₁ (Fin.natAdd CovW₁₂.m d))
            simp [ρW', i₁, r₁, Fin.append_left, Fin.append_right]) k)
  have hsq_b : g₂.comp fW = ref₂.comp p₂ :=
    pullbackChainMap_sq_eq _ _ _ _ (by rw [Scheme.homOfLE_ι, Category.id_comp])
      CovW₂' CovW' CovW₂ CovP _ _ _ _ _ _ _ _ (by
        funext k
        refine Fin.addCases (fun c => by
            change ρW' (i₂ (Fin.castAdd CovW₂.m c)) = ρ₂P (r₂ (Fin.castAdd CovW₂.m c))
            simp only [ρW', i₂, r₂, Function.comp_apply, Fin.append_left]
            exact (congrFun hidx_prod c).symm)
          (fun d => by
            change ρW' (i₂ (Fin.natAdd CovW₁₂.m d)) = ρ₂P (r₂ (Fin.natAdd CovW₁₂.m d))
            simp [ρW', i₂, r₂, Fin.append_right]) k)
  have hsq_c : h₁.comp ref₁ = p₁₂_1 :=
    pullbackChainMap_comp_refinement rfl CovW₁₂ CovW₁ CovW₁' idx₁ hidx₁ r₁ hr₁ ρ₁₂_1 hρ₁₂_1
      (funext fun c => Fin.append_left ρ₁₂_1 id c)
  have hsq_d : h₂.comp ref₂ = p₁₂_2 :=
    pullbackChainMap_comp_refinement _ CovW₁₂ CovW₂ CovW₂' idx₂ hidx₂ r₂ hr₂ ρ₁₂_2 hρ₁₂_2
      (funext fun c => Fin.append_left ρ₁₂_2 id c)
  have hidx_e : i₂ ∘ idx₂ = i₁ ∘ idx₁ :=
    funext fun c => by simp [i₁, i₂, idx₁, idx₂, Fin.append_left]
  have hmor_e : j₂ ≫ P.homOfLE (le_sup_right : W₂ ≤ W₁ ⊔ W₂) =
      j₁ ≫ P.homOfLE (le_sup_left : W₁ ≤ W₁ ⊔ W₂) := by
    rw [← cancel_mono (W₁ ⊔ W₂).ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
      Scheme.homOfLE_ι, hcomm]
  have hsq_e : h₂.comp g₂ = h₁.comp g₁ :=
    pullbackChainMap_sq_eq _ _ _ _ hmor_e CovW₁₂ CovW₂' CovW₁' CovW' _ _ _ _ _ _ _ _ hidx_e
  -- Excision quasi-iso `exc_W : Fib(g₁) → Fib(h₂)` and refinement quasi-isos:
  let exc_W := KComplex.fibMap g₂ h₁ hsq_e
  have hexc_W_qis : exc_W.IsQuasiIso :=
    HodgeComputer.Formal.CechDeRham.purityKunneth_openUnion_exc.{u} sP W₁ W₂ j₁ j₂ hcomm hrange
      CovW' CovW₁' CovW₂' CovW₁₂ i₁ hi₁ i₂ hi₂ idx₁ hidx₁ idx₂ hidx₂ hidx_e hsq_e
  let Φ := KComplex.fibCompMap fW g₁
  let Ψ := exc_W.comp Φ
  let ref₁_fib : KChainMap (KComplex.fib p₁) (KComplex.fib (g₁.comp fW)) :=
    KComplex.fibMap (KChainMap.id (cechDeRhamComplex sP CovP)) ref₁
      (by rw [KChainMap.comp_id]; exact hsq_a)
  let ref₂_fib : KChainMap (KComplex.fib p₁₂_2) (KComplex.fib h₂) :=
    KComplex.fibMap ref₂ (KChainMap.id (cechDeRhamComplex (j₁ ≫ W₁.ι ≫ sP) CovW₁₂))
      (by rw [KChainMap.id_comp]; exact hsq_d)
  have href₁_fib_qis : ref₁_fib.IsQuasiIso :=
    KComplex.fibMap_isQuasiIso _ _ _
      (fun d => by rw [KChainMap.mapH_id]; exact Function.bijective_id)
      (refinementMap_isQuasiIso (W₁.ι ≫ sP) CovW₁ CovW₁' r₁ hr₁)
  have href₂_fib_qis : ref₂_fib.IsQuasiIso :=
    KComplex.fibMap_isQuasiIso _ _ _
      (refinementMap_isQuasiIso (W₂.ι ≫ sP) CovW₂ CovW₂' r₂ hr₂)
      (fun d => by rw [KChainMap.mapH_id]; exact Function.bijective_id)
  have hsq_final : Ψ.comp ref₁_fib = ref₂_fib.comp ψ_P := by
    apply KChainMap.ext; intro d
    refine LinearMap.ext fun p => Prod.ext ?_ ?_
    · exact LinearMap.congr_fun (congrArg (fun φ => φ.f d) hsq_b) p.1
    · exact LinearMap.congr_fun (congrArg (fun φ => φ.f (d - 1)) hsq_c) p.2
  have hΨ_van : Subsingleton ((KComplex.fib Ψ).H n) :=
    H_subsingleton_of_qis (KComplex.fibMap ref₁_fib ref₂_fib hsq_final)
      (KComplex.fibMap_isQuasiIso _ _ hsq_final href₁_fib_qis href₂_fib_qis) n hvan
  have hΦ_van : Subsingleton ((KComplex.fib Φ).H n) :=
    H_subsingleton_of_qis_symm
      (KComplex.fibMap (KChainMap.id (KComplex.fib (g₁.comp fW))) exc_W (by rw [KChainMap.comp_id]))
      (KComplex.fibMap_isQuasiIso _ _ _
        (fun d => by rw [KChainMap.mapH_id]; exact Function.bijective_id) hexc_W_qis)
      n hΨ_van
  have hfW_van : Subsingleton ((KComplex.fib fW).H n) :=
    fib_vanish_of_fibCompMap_fib_vanish fW g₁ n hΦ_van
  exact @Equiv.subsingleton _ _
    (H_dR_support_equiv (j := (W₁ ⊔ W₂).ι) (sX := sP) rfl hP hW CovP CovW' ρW' hρW' n).symm.toEquiv
    hfW_van

end OpenUnionProof

end HodgeComputer.CechDeRham

end

universe u

theorem solution : HodgeComputer.CechDeRham.PurityKunnethOpenUnionVanishProp.{u} :=
  @HodgeComputer.CechDeRham.openUnion_vanish_of_fibMap_vanish.{u}
