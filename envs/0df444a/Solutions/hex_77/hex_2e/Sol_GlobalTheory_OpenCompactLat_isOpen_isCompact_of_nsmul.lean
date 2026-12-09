-- Prove2me | solution 1 for GlobalTheory.OpenCompactLat.isOpen_isCompact_of_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T22:38:30.80362+00:00
-- url     : https://prove2.me/submissions/6e7d62d2-92fb-49e0-a3d4-981d530b66d2

import Mathlib
set_option autoImplicit false

theorem solution {k : Type} [Field k] [TopologicalSpace k] [IsTopologicalRing k] {Y Y' : Type}
    (A A₀ : AddSubgroup (Matrix Y Y' k)) (ho : IsOpen (A₀ : Set (Matrix Y Y' k)))
    (hc : IsCompact (A₀ : Set (Matrix Y Y' k))) (M N : ℕ) (hM : (M : k) ≠ 0) (hN : (N : k) ≠ 0)
    (h1 : ∀ x ∈ A, M • x ∈ A₀) (h2 : ∀ y ∈ A₀, N • y ∈ A) :
    IsOpen (A : Set (Matrix Y Y' k)) ∧ IsCompact (A : Set (Matrix Y Y' k)) := by
  have hcont : ∀ r : k, Continuous (fun x : Matrix Y Y' k => r • x) := fun r => continuous_const_smul r
  -- openness
  have hO : IsOpen ((fun x : Matrix Y Y' k => (N : k)⁻¹ • x) ⁻¹' (A₀ : Set (Matrix Y Y' k))) :=
    ho.preimage (hcont _)
  have hsub : (fun x : Matrix Y Y' k => (N : k)⁻¹ • x) ⁻¹' (A₀ : Set (Matrix Y Y' k)) ⊆ A := by
    intro x hx
    have := h2 _ hx
    rwa [← Nat.cast_smul_eq_nsmul k, smul_smul, mul_inv_cancel₀ hN, one_smul] at this
  have hAo : IsOpen (A : Set (Matrix Y Y' k)) := by
    apply AddSubgroup.isOpen_of_mem_nhds
    exact Filter.mem_of_superset (hO.mem_nhds (x := 0) (by simp)) hsub
  refine ⟨hAo, ?_⟩
  have hK : IsCompact ((fun x : Matrix Y Y' k => (M : k)⁻¹ • x) '' (A₀ : Set (Matrix Y Y' k))) :=
    hc.image (hcont _)
  apply hK.of_isClosed_subset (AddSubgroup.isClosed_of_isOpen A hAo)
  intro x hx
  refine ⟨M • x, h1 x hx, ?_⟩
  simp only
  rw [← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hM, one_smul]
