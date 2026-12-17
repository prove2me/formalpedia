-- Prove2me | solution 1 for GlobalTheory.KSSymm.dual_smul_comm
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T07:43:28.53839+00:00
-- url     : https://prove2.me/submissions/b846f38b-fcbe-4a6f-b3e8-37700c1cfae3

import Mathlib
set_option maxHeartbeats 400000

noncomputable section
open NumberField TensorProduct

theorem solution {S L : Type*} [CommRing S] [AddCommGroup L] [Module S L] [Module.Invertible S L]
    (ℓ : Module.Dual S L) (x y : L) : ℓ x • y = ℓ y • x := by
  classical
  set ev := contractLeft S L with hev
  have hbij : Function.Bijective ev := (Module.Invertible.linearEquiv S L).bijective
  obtain ⟨t, ht⟩ := hbij.2 1
  let Ψ : Module.Dual S L ⊗[S] L →ₗ[S] Module.End S L :=
    TensorProduct.lift (LinearMap.smulRightₗ : (L →ₗ[S] S) →ₗ[S] L →ₗ[S] L →ₗ[S] L)
  have hΨ : ∀ (f : Module.Dual S L) (x y : L), Ψ (f ⊗ₜ x) y = f y • x := by
    intro f x y; simp [Ψ]
  obtain ⟨lam, hlam⟩ := (Module.Invertible.toModuleEnd_bijective S L).2 (Ψ t)
  have hlam' : ∀ y : L, Ψ t y = lam • y := by
    intro y; rw [← hlam]; simp
  have hw : ∀ w, w = ev w • t := by
    intro w
    apply hbij.1
    simp [ht]
  have R : ∀ (f : Module.Dual S L) (x y : L), f y • x = (lam * f x) • y := by
    intro f x y
    have h1 : Ψ (f ⊗ₜ x) = (ev (f ⊗ₜ x)) • Ψ t := by
      conv_lhs => rw [hw (f ⊗ₜ x), map_smul]
    have := congrArg (fun T => T y) h1
    simp only [hΨ, hev, contractLeft_apply, LinearMap.smul_apply, hlam', smul_smul] at this
    rw [this, mul_comm]
  -- λ = 1
  obtain ⟨T, hT⟩ := TensorProduct.exists_finset t
  have hone : ∑ i ∈ T, i.1 i.2 = 1 := by
    have := congrArg ev hT
    rw [ht] at this
    simpa [hev, contractLeft_apply] using this.symm
  have hkill : ∀ i ∈ T, (1 - lam) * (i.1 i.2 * i.1 i.2) = 0 := by
    intro i _
    refine FaithfulSMul.eq_of_smul_eq_smul (M := S) (α := L) (fun y => ?_)
    have ha := R i.1 i.2 i.2
    have hb := R i.1 y i.2
    have h0 : ((1 - lam) * i.1 i.2) • i.2 = 0 := by
      calc ((1 - lam) * i.1 i.2) • i.2 = i.1 i.2 • i.2 - (lam * i.1 i.2) • i.2 := by
            rw [sub_mul, one_mul, sub_smul]
        _ = 0 := by rw [← ha]; simp
    calc ((1 - lam) * (i.1 i.2 * i.1 i.2)) • y = ((1 - lam) * i.1 i.2) • (i.1 i.2 • y) := by
          rw [← mul_smul, mul_assoc]
      _ = ((1 - lam) * i.1 i.2) • ((lam * i.1 y) • i.2) := by rw [hb]
      _ = (lam * i.1 y) • (((1 - lam) * i.1 i.2) • i.2) := smul_comm _ _ _
      _ = (0 : S) • y := by rw [h0, smul_zero, zero_smul]
  have hspan : Ideal.span (((fun i : Module.Dual S L × L => i.1 i.2) '' (T : Set (Module.Dual S L × L)))) = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← hone]
    exact Ideal.sum_mem _ (fun i hi => Ideal.subset_span ⟨i, hi, rfl⟩)
  have hspan2 := Ideal.span_pow_eq_top _ hspan 2
  have hle : Ideal.span ((fun x : S => x ^ 2) '' ((fun i : Module.Dual S L × L => i.1 i.2) '' (T : Set (Module.Dual S L × L))))
      ≤ LinearMap.ker (LinearMap.mulLeft S (1 - lam)) := by
    rw [Ideal.span_le]
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    simpa [pow_two] using hkill i hi
  have h1 : (1 : S) ∈ LinearMap.ker (LinearMap.mulLeft S (1 - lam)) := by
    apply hle
    rw [hspan2]; trivial
  have hlam1 : lam = 1 := by
    have : (1 - lam) * 1 = 0 := h1
    rw [mul_one, sub_eq_zero] at this
    exact this.symm
  subst hlam1
  have := R ℓ x y
  simp at this
  rw [this]
