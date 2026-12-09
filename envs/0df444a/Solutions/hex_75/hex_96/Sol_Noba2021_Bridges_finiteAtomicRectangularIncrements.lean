-- Prove2me | solution 1 for Noba2021.Bridges.finiteAtomicRectangularIncrements
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:27:19.906515+00:00
-- url     : https://prove2.me/submissions/d0eb876e-5b78-4b55-8b1e-e1523f69d4a9

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (M : Measure (ℝ≥0 × ℝ))
    (hN : ∀ S : Set (ℝ≥0 × ℝ), NullMeasurableSet S M)
    (hFin : ∀ (t : ℝ≥0) (S : Set (ℝ≥0 × ℝ)), (∀ a∈S, a.1≤t) → ∃ n : ℕ, M S=(n:ℝ≥0∞)) :
    let C (s t : ℝ≥0) (B : Set ℝ) := ⌊(M (Ioc s t ×ˢ B)).toReal⌋₊
    (∀ B : Set ℝ, C 0 0 B=0) ∧
    (∀ (t : ℝ≥0) (A B : Set ℝ), Disjoint A B → C 0 t (A∪B)=C 0 t A+C 0 t B) ∧
    (∀ B : Set ℝ, Monotone (fun t => C 0 t B)) ∧
    (∀ (s t : ℝ≥0) (B : Set ℝ), s≤t → C 0 t B-C 0 s B=C s t B) := by
  dsimp only
  let C (s t : ℝ≥0) (B : Set ℝ) := ⌊(M (Ioc s t ×ˢ B)).toReal⌋₊
  have hn (s t : ℝ≥0) (B : Set ℝ) : M (Ioc s t ×ˢ B)=(C s t B:ℝ≥0∞) := by
    obtain ⟨n,hn⟩ := hFin t (Ioc s t ×ˢ B) (fun a ha => ha.1.2)
    simp [C,hn]
  refine ⟨?_,?_,?_,?_⟩
  · intro B
    simp [C]
  · intro t A B hAB
    have hD : Disjoint (Ioc (0:ℝ≥0) t ×ˢ A) (Ioc (0:ℝ≥0) t ×ˢ B) :=
      disjoint_left.mpr (fun z hz h'z => Set.disjoint_left.mp hAB hz.2 h'z.2)
    have h := measure_union₀ (hN (Ioc (0:ℝ≥0) t ×ˢ B)) hD.aedisjoint
    rw [← Set.prod_union,hn,hn,hn] at h
    exact_mod_cast h
  · intro B s t hst
    have hS : Ioc (0:ℝ≥0) s ⊆ Ioc 0 t := Ioc_subset_Ioc_right hst
    have h := measure_mono (μ:=M) (Set.prod_mono hS (Subset.rfl : B⊆B))
    rw [hn,hn] at h
    exact_mod_cast h
  · intro s t B hst
    have hD : Disjoint (Ioc (0:ℝ≥0) s ×ˢ B) (Ioc s t ×ˢ B) :=
      disjoint_left.mpr (fun z hz h'z => (not_lt_of_ge hz.1.2) h'z.1.1)
    have h := measure_union₀ (hN (Ioc s t ×ˢ B)) hD.aedisjoint
    have h0s : (0 : ℝ≥0) ≤ s := bot_le
    rw [← Set.union_prod, Ioc_union_Ioc_eq_Ioc h0s hst,hn,hn,hn] at h
    have he : C 0 t B=C 0 s B+C s t B := by exact_mod_cast h
    change C 0 t B-C 0 s B=C s t B
    omega
