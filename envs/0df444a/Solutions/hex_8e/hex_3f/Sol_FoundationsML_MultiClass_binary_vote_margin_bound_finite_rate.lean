-- Prove2me | solution 1 for FoundationsML.MultiClass.binary_vote_margin_bound_finite_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:19:59.565736+00:00
-- url     : https://prove2.me/submissions/04b745e9-ec35-4363-9042-580c6fb7e001

import Mathlib
import Theorems.hex_01.hex_9a.Thm_FoundationsML_MultiClass_binary_vote_margin_bound_finite_eq8

open FoundationsML.MultiClass

open MeasureTheory Finset in
theorem solution {X J : Type*} [MeasurableSpace X] [Fintype J] [Nonempty J]
    (hJ : 2 ≤ Fintype.card J)
    (D : Measure (X × Bool)) [IsProbabilityMeasure D]
    (h : J → X → ℝ) (hh : ∀ j x, h j x = 1 ∨ h j x = -1) (hmeas : ∀ j, Measurable (h j))
    (m : ℕ) (hm : 0 < m) (δ : ℝ) (hδ : 0 < δ) :
    ∃ E : Set (Fin m → X × Bool), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi fun _ : Fin m => D).real E ∧
      ∀ S ∈ E, ∀ a : J → ℝ, (∀ j, 0 ≤ a j) → ∑ j, a j = 1 → ∀ θ : ℝ, 0 < θ →
        D.real {z | (if z.2 then (1 : ℝ) else -1) * ∑ j, a j * h j z.1 ≤ 0} ≤
          (1 / (m : ℝ)) * ((univ.filter fun i =>
            (if (S i).2 then (1 : ℝ) else -1) * ∑ j, a j * h j (S i).1 ≤ θ).card : ℝ) +
          2 * Real.sqrt (Real.log (Fintype.card J) / m) +
          Real.sqrt (Real.log (
            (max 1 ⌈4 / θ ^ 2 * Real.log (m / Real.log (Fintype.card J))⌉₊ : ℕ) *
            ((max 1 ⌈4 / θ ^ 2 * Real.log (m / Real.log (Fintype.card J))⌉₊ : ℕ) + 1) ^ 2 *
            Fintype.card J ^ (max 1 ⌈4 / θ ^ 2 * Real.log (m / Real.log (Fintype.card J))⌉₊) / δ) /
            (2 * m)) := by
  obtain ⟨E, hE, hEμ, hEb⟩ := binary_vote_margin_bound_finite_eq8 D h hh hmeas m hm δ hδ
  refine ⟨E, hE, hEμ, fun S hS a ha0 ha1 θ hθ => ?_⟩
  set L := Real.log (Fintype.card J) with hL
  have hL0 : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < Fintype.card J by omega))
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set N := max 1 ⌈4 / θ ^ 2 * Real.log (m / L)⌉₊ with hN
  have hN0 : 0 < N := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hb := hEb S hS a ha0 ha1 θ hθ N hN0
  have hNge : 4 / θ ^ 2 * Real.log (m / L) ≤ N := by
    calc 4 / θ ^ 2 * Real.log (m / L) ≤ (⌈4 / θ ^ 2 * Real.log (m / L)⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ N := by exact_mod_cast le_max_right _ _
  have hexp : Real.exp (-(N * θ ^ 2 / 8)) ≤ Real.sqrt (L / m) := by
    have hpos : 0 < L / m := div_pos hL0 hmR
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]
    apply Real.exp_le_exp.2
    have h1 : Real.log (L / m) = -Real.log (m / L) := by
      rw [← Real.log_inv, inv_div]
    rw [h1]
    have hθ2 : 0 < θ ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hNge (show 0 ≤ θ ^ 2 / 8 by positivity)
    have e : θ ^ 2 / 8 * (4 / θ ^ 2 * Real.log (m / L)) = Real.log (m / L) / 2 := by
      field_simp; ring
    rw [e] at this
    nlinarith
  calc _ ≤ _ := hb
    _ ≤ _ := by gcongr
