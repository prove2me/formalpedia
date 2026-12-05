-- Prove2me | solution 1 for RegretMatching.Main.step_M5
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:45:57.545212+00:00
-- url     : https://prove2.me/submissions/214ac73f-5357-4770-828c-f52161c7cd0d

import Mathlib
import Definitions.hex_59.hex_e8.Def_RegretMatching_Main_Setting
import Theorems.hex_fd.hex_f2.Thm_RegretMatching_Main_step_M4
import Theorems.hex_23.hex_7d.Thm_RegretMatching_Main_piMat_stochastic_diag_pos

open MeasureTheory ProbabilityTheory Filter Topology
open RegretMatching.Main Finset

theorem solution
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Nonempty (S i)]
    (u : ι → (∀ i, S i) → ℝ) (M : ι → ℝ) (hM : ∀ i s, |u i s| ≤ M i)
    (μ : ℝ) (hμ : ∀ i, 2 * M i * ((Fintype.card (S i) : ℝ) - 1) < μ)
    (i : ι) :
    ∃ C : ℝ, ∀ (p₁ : ∀ i, S i → ℝ), (∀ i, p₁ i ∈ stdSimplex ℝ (S i)) →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (play : ℕ → Ω → (∀ i, S i)), IsPlay (rmMixed u μ p₁) P play →
        ∀ (t w : ℕ) (ht : 1 ≤ t), 1 ≤ w → ∀ h : Fin t → (∀ i, S i),
          P {ω | hist play t ω = h} ≠ 0 → ∀ (j : S i) (s : ∀ i, S i),
          |alpha u μ P play h i w j s - alphaHat u μ h (h ⟨t - 1, by omega⟩) i w j s|
            ≤ C * ((w : ℝ) ^ 2 / t) := by
  classical
  obtain ⟨C, hC⟩ := step_M4 u M hM μ hμ
  refine ⟨((Fintype.card (S i) : ℝ) + 1) * C, ?_⟩
  intro p hp Ω _ P _ play hplay t w ht hw h hh j s
  let a (k : S i) := condProb P play h {ω | play (t + w - 1) ω = Function.update s i k}
  let b (k : S i) := shatProb u μ h (h ⟨t - 1, by omega⟩) w (Function.update s i k)
  let K (k : S i) := PiMat u μ h i k j
  let E := C * ((w : ℝ) ^ 2 / t)
  have err (k : S i) : |a k - b k| ≤ E :=
    hC p hp Ω P play hplay t w ht hw h hh (Function.update s i k)
  have rows := (piMat_stochastic_diag_pos u M hM μ hμ i ht h).1
  have term (k : S i) : |K k * (a k - b k)| ≤ E := by
    have hn : 0 ≤ K k := ((rows k).1 j)
    have hu : K k ≤ 1 := calc
      _ ≤ ∑ l, PiMat u μ h i k l := single_le_sum (fun l _ => (rows k).1 l) (mem_univ j)
      _ = 1 := (rows k).2
    rw [abs_mul, abs_of_nonneg hn]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (err k)
  have sumBound : |∑ k, K k * (a k - b k)| ≤ (Fintype.card (S i) : ℝ) * E := calc
    _ ≤ ∑ k, |K k * (a k - b k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : S i, E := sum_le_sum (fun k _ => term k)
    _ = _ := by simp
  change |((∑ k, K k * a k) - a j) - ((∑ k, K k * b k) - b j)| ≤ _
  have rearr : ((∑ k, K k * a k) - a j) - ((∑ k, K k * b k) - b j) =
      (∑ k, K k * (a k - b k)) - (a j - b j) := by
    simp only [mul_sub, sum_sub_distrib]
    ring
  rw [rearr]
  calc
    _ ≤ |∑ k, K k * (a k - b k)| + |a j - b j| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (∑ k, K k * (a k - b k)) 0 (a j - b j)
    _ ≤ (Fintype.card (S i) : ℝ) * E + E := add_le_add sumBound (err j)
    _ = _ := by dsimp [E]; ring
