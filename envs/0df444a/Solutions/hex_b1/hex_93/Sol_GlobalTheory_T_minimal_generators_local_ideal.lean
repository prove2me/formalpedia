-- Prove2me | solution 1 for GlobalTheory.T.minimal_generators_local_ideal
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T04:45:51.796323+00:00
-- url     : https://prove2.me/submissions/a6cf1a8c-0b2b-4817-a1f6-c0d208eaa8a3

import Mathlib
noncomputable section
open NumberField Matrix

theorem solution : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (I : Ideal R),
    ∃ (r : ℕ) (t : Fin r → R), Ideal.span (Set.range t) = I ∧
      ∀ x : Fin r → R, ∑ i, x i * t i ∈ IsLocalRing.maximalIdeal R * I → ∀ i, x i ∈ IsLocalRing.maximalIdeal R := by
  intro R _ _ _ I
  set m := IsLocalRing.maximalIdeal R with hm
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite R I := inferInstance
  let P : Submodule R I := m • (⊤ : Submodule R I)
  let f : I →ₛₗ[Ideal.Quotient.mk m] (I ⧸ P) :=
    { toFun := Submodule.mkQ P
      map_add' := fun a b => map_add _ a b
      map_smul' := fun a x => by
        rfl }
  have hf : Function.Surjective f := Submodule.mkQ_surjective P
  have : Module.Finite (R ⧸ m) (I ⧸ P) := Module.Finite.of_surjective f hf
  let b := Module.finBasis (R ⧸ m) (I ⧸ P)
  choose u hu using fun i => hf (b i)
  refine ⟨_, fun i => (u i : R), ?_, ?_⟩
  · apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact (u i).2
    · have hN : Submodule.span R (Set.range u) = ⊤ := by
        rw [eq_top_iff]
        apply Submodule.le_of_map_mkQ_le_map_mkQ_of_le_jacobson_bot (I := m)
          (N := ⊤) (N' := Submodule.span R (Set.range u)) Module.Finite.fg_top
        · exact IsLocalRing.maximalIdeal_le_jacobson _
        · rintro _ ⟨y, -, rfl⟩
          have hc := fun i => Ideal.Quotient.mk_surjective ((b.repr (Submodule.mkQ P y)) i)
          choose a ha using hc
          refine ⟨∑ i, a i • u i, Submodule.sum_mem _ (fun i _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)), ?_⟩
          rw [map_sum]
          conv_rhs => rw [← b.sum_repr (Submodule.mkQ P y)]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [map_smul, ← ha i]
          have := hu i
          change Submodule.mkQ P (u i) = b i at this
          rw [this]
          rfl
      intro y hy
      have : (⟨y, hy⟩ : I) ∈ Submodule.span R (Set.range u) := by rw [hN]; trivial
      have h2 := Submodule.mem_map_of_mem (f := I.subtype) this
      rw [Submodule.map_span] at h2
      have e : I.subtype '' Set.range u = Set.range (fun i => (u i : R)) := by
        rw [← Set.range_comp]; rfl
      rw [e] at h2
      exact h2
  · intro x hx i
    have h1 : ∑ i, x i • u i ∈ P := by
      rw [Submodule.mem_smul_top_iff]
      simpa [smul_eq_mul] using hx
    have h2 : ∑ i, (Ideal.Quotient.mk m (x i)) • b i = 0 := by
      have : Submodule.mkQ P (∑ i, x i • u i) = 0 := (Submodule.Quotient.mk_eq_zero P).2 h1
      rw [map_sum] at this
      rw [← this]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_smul, ← hu i]
      rfl
    have h3 := Fintype.linearIndependent_iff.1 b.linearIndependent _ h2 i
    exact Ideal.Quotient.eq_zero_iff_mem.1 h3
