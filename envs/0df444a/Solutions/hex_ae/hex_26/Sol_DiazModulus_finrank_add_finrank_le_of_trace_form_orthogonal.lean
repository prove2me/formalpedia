-- Prove2me | solution 1 for DiazModulus.finrank_add_finrank_le_of_trace_form_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:33:51.689836+00:00
-- url     : https://prove2.me/submissions/0056a06e-2249-4db1-9876-a09ab736a628

import Mathlib

open Polynomial

namespace DiazModulus

/-- If `ψ₀(IJ) = 0` for a nondegenerate `ψ₀`, then `dim I + dim J ≤ dim A` (Step 6). -/
theorem finrank_add_finrank_le_of_trace_form_orthogonal {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A] [FiniteDimensional k A] (ψ₀ : A →ₗ[k] k)
    (hψ₀ : ∀ x : A, (∀ y : A, ψ₀ (x * y) = 0) → x = 0) (I J : Submodule k A) (hIJ : ∀ x ∈ I, ∀ y ∈ J, ψ₀ (x * y) = 0) :
    Module.finrank k I + Module.finrank k J ≤ Module.finrank k A := by
  let Φ : A →ₗ[k] Module.Dual k A := (LinearMap.mul k A).compr₂ ψ₀
  have hΦ : ∀ x y, Φ x y = ψ₀ (x * y) := fun x y => rfl
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    apply hψ₀ x
    intro y
    rw [← hΦ, LinearMap.mem_ker.mp hx, LinearMap.zero_apply]
  have hle : J.map Φ ≤ I.dualAnnihilator := by
    rintro _ ⟨y, hy, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro x hx
    rw [hΦ, mul_comm]
    exact hIJ x hx y hy
  have h1 : Module.finrank k J = Module.finrank k (J.map Φ) :=
    (Submodule.equivMapOfInjective Φ hinj J).finrank_eq
  have h2 := Submodule.finrank_mono hle
  have h3 := Subspace.finrank_add_finrank_dualAnnihilator_eq I
  omega

end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A] [FiniteDimensional k A] (ψ₀ : A →ₗ[k] k)
    (hψ₀ : ∀ x : A, (∀ y : A, ψ₀ (x * y) = 0) → x = 0) (I J : Submodule k A) (hIJ : ∀ x ∈ I, ∀ y ∈ J, ψ₀ (x * y) = 0) :
    Module.finrank k I + Module.finrank k J ≤ Module.finrank k A :=
  DiazModulus.finrank_add_finrank_le_of_trace_form_orthogonal ψ₀ hψ₀ I J hIJ
