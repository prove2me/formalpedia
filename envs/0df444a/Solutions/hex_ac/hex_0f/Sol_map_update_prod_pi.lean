-- Prove2me | solution 1 for map_update_prod_pi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:53:53.597137+00:00
-- url     : https://prove2.me/submissions/5b3542f1-df54-4602-b020-895f3bd47a68

import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs
variable (i : Fin n) (f : (Fin n → Ω) → ℝ)
theorem _root_.solution :
    Measure.map (fun p : Ω × (Fin n → Ω) => Function.update p.2 i p.1) ((μs i).prod μˢ) = μˢ := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply]
  · have preimage_eq : (fun p : Ω × (Fin n → Ω) => Function.update p.2 i p.1) ⁻¹' (Set.univ.pi s) =
        (s i) ×ˢ (Set.univ.pi (fun j => if j = i then Set.univ else s j)) := by
      ext ⟨y, x⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
      constructor
      · intro h
        constructor
        · have := h i; simp only [Function.update_self] at this; exact this
        · intro j
          by_cases hj : j = i
          · simp [hj]
          · have := h j; simp only [Function.update_of_ne hj] at this
            simp [hj, this]
      · intro ⟨hy, hx⟩ j
        by_cases hj : j = i
        · subst hj; simp only [Function.update_self]; exact hy
        · simp only [Function.update_of_ne hj]
          have := hx j; simp only [hj, ↓reduceIte] at this; exact this
    rw [preimage_eq, Measure.prod_prod]
    have pi_eq : μˢ (Set.univ.pi (fun j => if j = i then Set.univ else s j)) =
        ∏ j : Fin n, (if j = i then 1 else μs j (s j)) := by
      rw [Measure.pi_pi]
      congr 1 with j
      by_cases hj : j = i
      · subst hj; simp only [↓reduceIte, measure_univ]
      · simp only [hj, ↓reduceIte]
    rw [pi_eq]
    have h_ite : ∀ j, (if j = i then (1 : ENNReal) else μs j (s j)) =
                      (if j ∈ Finset.univ.erase i then μs j (s j) else 1) := by
      intro j
      by_cases hj : j = i
      · simp [hj]
      · simp [hj]
    simp_rw [h_ite]
    rw [Fintype.prod_extend_by_one, mul_comm, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  · have : (fun p : Ω × (Fin n → Ω) => Function.update p.2 i p.1) =
           (fun q : (Fin n → Ω) × Ω => Function.update q.1 i q.2) ∘ Prod.swap := rfl
    rw [this]
    exact (measurable_update' (a := i)).comp measurable_swap
  · exact MeasurableSet.univ_pi (fun j => hs j)
