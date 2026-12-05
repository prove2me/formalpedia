-- Prove2me | solution 1 for WeilConjectures.Etale.HenselPair.exists_completeOrthogonalIdempotents_finite
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:51:43.767213+00:00
-- url     : https://prove2.me/submissions/9d70234b-f09d-4411-834c-2483050a4c80

import Mathlib
import Definitions.hex_61.hex_57.Def_WeilConjectures_Etale_HenselianFiniteIdem

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.HenselPair.exists_completeOrthogonalIdempotents_finite`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open Polynomial IsLocalRing TensorProduct

namespace WeilConjectures.Etale.HenselPair

universe u v

/-- A finite algebra over a henselian local ring splits into local factors by idempotents -/
theorem _root_.solution {A : Type u} [CommRing A]
    [HenselianLocalRing A] (C : Type v) [CommRing C] [Algebra A C] [Module.Finite A C] :
    ∃ (n : ℕ) (ε : Fin n → C), CompleteOrthogonalIdempotents ε ∧
      ∀ i (M₁ M₂ : Ideal C), M₁.IsMaximal → M₂.IsMaximal → ε i ∉ M₁ → ε i ∉ M₂ → M₁ = M₂ := by
  obtain ⟨R', _, _, _, P, _, _, n, e, he, P', _, _, hbij, -, H⟩ :=
    Algebra.exists_etale_completeOrthogonalIdempotents_forall_liesOver_eq (R := A) (S := C)
      (maximalIdeal A)
  obtain ⟨τ, hτ⟩ := exists_section_comap_eq P hbij

  let φ : R' ⊗[A] C →ₐ[A] C :=
    Algebra.TensorProduct.lift ((Algebra.ofId A C).comp τ) (AlgHom.id A C)
      (fun _ _ ↦ Commute.all _ _)
  have hφ : Function.Surjective φ := fun c ↦ ⟨1 ⊗ₜ c, by simp [φ]⟩

  have hlies : ∀ (M : Ideal C), M.IsMaximal → (M.comap φ.toRingHom).LiesOver P := by
    intro M _
    refine ⟨?_⟩
    rw [Ideal.under, Ideal.comap_comap, ← hτ, ← comap_eq_maximalIdeal (A := A) M,
      Ideal.comap_comap]
    congr 1
    ext r
    simp [φ, Algebra.TensorProduct.algebraMap_apply]
  have hcomp := he.map φ.toRingHom

  have hlast : φ (e (Fin.last n)) = 0 := by
    refine eq_zero_of_isIdempotentElem_of_mem_jacobson (hcomp.idem _) ?_
    rw [Ideal.jacobson, Ideal.mem_sInf]
    rintro M ⟨-, hM⟩
    have := hlies M hM
    exact (H (M.comap φ.toRingHom) inferInstance this).1
  refine ⟨n, fun i ↦ φ (e i.castSucc), ⟨hcomp.1.embedding Fin.castSuccEmb, ?_⟩, ?_⟩
  · have := hcomp.complete
    rw [Fin.sum_univ_castSucc] at this
    simpa [hlast] using this
  · intro i M₁ M₂ hM₁ hM₂ h₁ h₂
    have e₁ := (H (M₁.comap φ.toRingHom) inferInstance (hlies M₁ hM₁)).2 i h₁
    have e₂ := (H (M₂.comap φ.toRingHom) inferInstance (hlies M₂ hM₂)).2 i h₂
    exact Ideal.comap_injective_of_surjective φ.toRingHom hφ (e₁.trans e₂.symm)

end WeilConjectures.Etale.HenselPair
end

end
