-- Prove2me | solution 1 for DiazModulus.exists_pencil_member_finrank_ker_ge
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:32:15.163978+00:00
-- url     : https://prove2.me/submissions/eb423a34-46c1-43a7-b517-280f47352df1

import Mathlib

open Polynomial

namespace DiazModulus

/-- A linear map sending `K` into `W₀` has kernel of dimension at least `dim K - dim W₀`. -/
theorem exists_pencil_member_finrank_ker_ge_aux_ker {k : Type*} [Field k] {V W : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (W₀ : Submodule k W) (f : V →ₗ[k] W) (K : Submodule k V) (hK : ∀ y ∈ K, f y ∈ W₀) :
    Module.finrank k K ≤ Module.finrank k (LinearMap.ker f) + Module.finrank k W₀ := by
  set g := f.domRestrict K
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  have hr : Module.finrank k (LinearMap.range g) ≤ Module.finrank k W₀ := by
    apply Submodule.finrank_mono
    rintro _ ⟨y, rfl⟩
    exact hK y.1 y.2
  have hk : Module.finrank k (LinearMap.ker g) ≤ Module.finrank k (LinearMap.ker f) := by
    let h : LinearMap.ker g →ₗ[k] LinearMap.ker f :=
      { toFun := fun z => ⟨z.1.1, by
          have := z.2
          simp only [LinearMap.mem_ker, g, LinearMap.domRestrict_apply] at this
          simpa [LinearMap.mem_ker] using this⟩
        map_add' := fun a b => rfl
        map_smul' := fun a b => rfl }
    apply LinearMap.finrank_le_finrank_of_injective (f := h)
    intro a b hab
    have : (h a).1 = (h b).1 := congrArg Subtype.val hab
    exact Subtype.ext (Subtype.ext this)
  omega

/-- A pencil of maps between spaces of dimension `2` and `≤ 2` over an algebraically closed field
has a nonzero member with a nonzero kernel vector. -/
theorem exists_pencil_member_finrank_ker_ge_aux_pencil {k : Type*} [Field k] [IsAlgClosed k] {Q R : Type*}
    [AddCommGroup Q] [Module k Q] [FiniteDimensional k Q] [AddCommGroup R] [Module k R]
    [FiniteDimensional k R] (hQ : Module.finrank k Q = 2) (hR : Module.finrank k R ≤ 2)
    (A₁ A₂ : Q →ₗ[k] R) :
    ∃ u v : k, ¬ (u = 0 ∧ v = 0) ∧ ∃ x : Q, x ≠ 0 ∧ u • A₁ x + v • A₂ x = 0 := by
  by_cases hinj : Function.Injective A₂
  · have hle := LinearMap.finrank_le_finrank_of_injective hinj
    have heq : Module.finrank k Q = Module.finrank k R := by omega
    have hsurj : Function.Surjective A₂ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).1 hinj
    let e : Q ≃ₗ[k] R := LinearEquiv.ofBijective A₂ ⟨hinj, hsurj⟩
    let E : Module.End k Q := e.symm.toLinearMap ∘ₗ A₁
    haveI : Nontrivial Q := Module.nontrivial_of_finrank_eq_succ hQ
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue E
    obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
    refine ⟨1, -c, by simp, x, hx.2, ?_⟩
    have h1 : E x = c • x := hx.apply_eq_smul
    have h2 : A₁ x = A₂ (c • x) := by
      have : e (E x) = A₁ x := by simp [E]
      rw [← this, h1]; rfl
    rw [h2, map_smul]; simp
  · simp only [Function.Injective, not_forall] at hinj
    obtain ⟨a, b, hab, hne⟩ := hinj
    refine ⟨0, 1, by simp, a - b, sub_ne_zero.2 hne, ?_⟩
    simp [map_sub, hab]

/-- Step 7, determinant argument: a pencil `uφ₁ + vφ₂ : V → W` mapping `V₀` (codim 2) into `W₀`
(dim ≤ 1, codim ≤ 2 or zero) has a member with kernel of dimension `≥ dim V₀` (k alg. closed). -/
theorem exists_pencil_member_finrank_ker_ge {k : Type*} [Field k] [IsAlgClosed k] {V W : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (V₀ : Submodule k V) (W₀ : Submodule k W) (φ₁ φ₂ : V →ₗ[k] W)
    (hV : Module.finrank k V = Module.finrank k V₀ + 2) (hW₀ : Module.finrank k W₀ ≤ 1)
    (hW : W₀ = ⊥ ∨ Module.finrank k W ≤ Module.finrank k W₀ + 2)
    (h₁ : ∀ x ∈ V₀, φ₁ x ∈ W₀) (h₂ : ∀ x ∈ V₀, φ₂ x ∈ W₀) :
    ∃ u v : k, ¬ (u = 0 ∧ v = 0) ∧
      Module.finrank k V₀ ≤ Module.finrank k (LinearMap.ker (u • φ₁ + v • φ₂)) := by
  classical
  rcases hW with hW0 | hWd
  · refine ⟨1, 0, by simp, ?_⟩
    apply Submodule.finrank_mono
    intro x hx
    have := h₁ x hx
    rw [hW0, Submodule.mem_bot] at this
    simp [LinearMap.mem_ker, this]
  · have hle₁ : V₀ ≤ LinearMap.ker (W₀.mkQ ∘ₗ φ₁) := by
      intro x hx; simp [LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero, h₁ x hx]
    have hle₂ : V₀ ≤ LinearMap.ker (W₀.mkQ ∘ₗ φ₂) := by
      intro x hx; simp [LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero, h₂ x hx]
    let A₁ := V₀.liftQ (W₀.mkQ ∘ₗ φ₁) hle₁
    let A₂ := V₀.liftQ (W₀.mkQ ∘ₗ φ₂) hle₂
    have hQ : Module.finrank k (V ⧸ V₀) = 2 := by
      have := Submodule.finrank_quotient_add_finrank V₀
      omega
    have hR : Module.finrank k (W ⧸ W₀) ≤ 2 := by
      have := Submodule.finrank_quotient_add_finrank W₀
      omega
    obtain ⟨u, v, huv, xb, hxb, hker⟩ := exists_pencil_member_finrank_ker_ge_aux_pencil hQ hR A₁ A₂
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective V₀ xb
    refine ⟨u, v, huv, ?_⟩
    set ψ := u • φ₁ + v • φ₂
    have hxV : x ∉ V₀ := by
      intro h; exact hxb ((Submodule.Quotient.mk_eq_zero V₀).2 h)
    have hψx : ψ x ∈ W₀ := by
      have : (Submodule.Quotient.mk (ψ x) : W ⧸ W₀) = 0 := by
        simpa [A₁, A₂, ψ] using hker
      exact (Submodule.Quotient.mk_eq_zero W₀).1 this
    let K := W₀.comap ψ
    have hVK : V₀ < K := by
      refine lt_of_le_of_ne ?_ ?_
      · intro y hy
        show ψ y ∈ W₀
        simp only [ψ, LinearMap.add_apply, LinearMap.smul_apply]
        exact W₀.add_mem (W₀.smul_mem _ (h₁ y hy)) (W₀.smul_mem _ (h₂ y hy))
      · intro h
        exact hxV (h ▸ (show x ∈ K from hψx))
    have hlt := Submodule.finrank_lt_finrank_of_lt hVK
    have hK := exists_pencil_member_finrank_ker_ge_aux_ker W₀ ψ K (fun y hy => hy)
    omega

end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] [IsAlgClosed k] {V W : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (V₀ : Submodule k V) (W₀ : Submodule k W) (φ₁ φ₂ : V →ₗ[k] W)
    (hV : Module.finrank k V = Module.finrank k V₀ + 2) (hW₀ : Module.finrank k W₀ ≤ 1)
    (hW : W₀ = ⊥ ∨ Module.finrank k W ≤ Module.finrank k W₀ + 2)
    (h₁ : ∀ x ∈ V₀, φ₁ x ∈ W₀) (h₂ : ∀ x ∈ V₀, φ₂ x ∈ W₀) :
    ∃ u v : k, ¬ (u = 0 ∧ v = 0) ∧
      Module.finrank k V₀ ≤ Module.finrank k (LinearMap.ker (u • φ₁ + v • φ₂)) :=
  DiazModulus.exists_pencil_member_finrank_ker_ge V₀ W₀ φ₁ φ₂ hV hW₀ hW h₁ h₂
