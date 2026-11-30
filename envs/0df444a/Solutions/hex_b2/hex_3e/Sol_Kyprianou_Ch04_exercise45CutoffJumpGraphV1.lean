-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45CutoffJumpGraphV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T11:39:36.762728+00:00
-- url     : https://prove2.me/submissions/1c9901ac-cb57-4a0d-9808-7399a112f169

import Mathlib
import Theorems.hex_dd.hex_d2.Thm_Kyprianou_Ch04_exercise45FiniteStepJumpV1
import Theorems.hex_29.hex_c9.Thm_Kyprianou_Ch04_exercise45UniformJumpLimitV1
import Theorems.hex_f1.hex_08.Thm_Kyprianou_Ch04_exercise45CanonicalJumpAtomLimitV1
open MeasureTheory Set Filter
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

/-- The uniform limit of simple finite marked steps has exactly the retained atom graph. -/
theorem solution (A : Set (ℝ × ℝ)) (F : ℕ → Finset (ℝ × ℝ))
    (e d : ℕ → ℝ) (he : Tendsto e atTop (nhds 0))
    (hmark : ∀ p ∈ A, p.2 ≠ 0)
    (hmem : ∀ n p, p ∈ F n ↔ p ∈ A ∧ e n ≤ |p.2|)
    (hinj : ∀ n p, p ∈ F n → ∀ q ∈ F n, p.1 = q.1 → p = q)
    (f : NNReal → ℝ) (T t : NNReal) (ht : 0 < t) (htT : t ≤ T) (l : ℝ)
    (hl : Tendsto f (nhdsWithin t (Iio t)) (nhds l))
    (hu : ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ s ≤ T,
      |d n * (s:ℝ) + (∑ p ∈ F n, if p.1 ≤ (s:ℝ) then p.2 else 0) - f s| < δ) :
    ∀ x : ℝ, ((t:ℝ),x) ∈ A ↔ f t - l = x ∧ x ≠ 0 := by
  let g (n : ℕ) (s : NNReal) := d n * (s:ℝ) +
    ∑ p ∈ F n, if p.1 ≤ (s:ℝ) then p.2 else 0
  let J (n : ℕ) := ∑ p ∈ F n, if p.1 = (t:ℝ) then p.2 else 0
  have hstep (n : ℕ) := Kyprianou.Ch04.exercise45FiniteStepJumpV1
    (F n) Prod.fst Prod.snd (d n) t ht
  choose L hL hEq using hstep
  have hJ : Tendsto J atTop (nhds (f t - l)) := by
    apply (Kyprianou.Ch04.exercise45UniformJumpLimitV1 g f T t ht htT L l hL hl hu).congr
    exact hEq
  apply Kyprianou.Ch04.exercise45CanonicalJumpAtomLimitV1 A e he t J (f t-l) hJ
  · exact fun x hx => hmark _ hx
  · intro n x hx he
    have hp := (hmem n ((t:ℝ),x)).mpr ⟨hx,he⟩
    dsimp [J]
    rw [Finset.sum_eq_single_of_mem ((t:ℝ),x) hp]
    · simp
    · intro q hq hne
      apply if_neg
      intro hqtime
      exact hne (hinj n q hq _ hp hqtime)
  · intro n hz
    apply Finset.sum_eq_zero
    intro p hp
    apply if_neg
    intro htime
    have h := (hmem n p).mp hp
    have heq : p = ((t:ℝ),p.2) := Prod.ext htime rfl
    exact (not_lt_of_ge h.2) (hz p.2 (heq ▸ h.1))
