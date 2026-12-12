-- Prove2me | solution 2 for GlobalTheory.DeRham.exists_finite_dualBasis
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T12:06:27.767415+00:00
-- url     : https://prove2.me/submissions/26bd37f1-2f18-4b15-998e-dba84990d8c7

import Mathlib
set_option autoImplicit false
theorem solution {R : Type} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] :
    ∃ (n : ℕ) (e : Fin n → M) (f : Fin n → Module.Dual R M), ∀ c, ∑ i, f i c • e i = c := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' R M
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
  refine ⟨n, fun i => g (Pi.single i 1), fun i => (LinearMap.proj i).comp s, fun c => ?_⟩
  have h1 : ∀ c, g (s c) = c := fun c => by simpa using LinearMap.congr_fun hs c
  conv_rhs => rw [← h1 c]
  conv_rhs => rw [show s c = ∑ i, (s c i) • (Pi.single i (1:R) : Fin n → R) from by
    ext j; simp [Finset.sum_apply, Pi.single_apply]]
  simp [map_sum]
