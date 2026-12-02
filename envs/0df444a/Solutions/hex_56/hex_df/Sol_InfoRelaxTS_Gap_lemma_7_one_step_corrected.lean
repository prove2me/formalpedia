-- Prove2me | solution 1 for InfoRelaxTS.Gap.lemma_7_one_step_corrected
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:27:40.00846+00:00
-- url     : https://prove2.me/submissions/4a6d701d-ae0f-4a0e-bae9-99535237efde

import Mathlib

open MeasureTheory ProbabilityTheory
namespace InfoRelaxTS.Gap

/-- Lemma 7 (one-step form, with the union over arms made explicit). -/
theorem lemma7_step {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {K : ℕ} (Astar : Ω → Fin K) (hA : Measurable Astar)
    (μU μL : Fin K → Ω → ℝ) (hU : ∀ a, Integrable (μU a) P) (hL : ∀ a, Integrable (μL a) P)
    (U L : Fin K → ℝ) :
    ∫ ω, μU (Astar ω) ω ∂P - ∑ b, (P (Astar ⁻¹' {b})).toReal * ∫ ω, μL b ω ∂P ≤
      ∑ a, ∫ ω, max (μU a ω - U a) 0 ∂P +
      ∑ b, (P (Astar ⁻¹' {b})).toReal * ∫ ω, max (L b - μL b ω) 0 ∂P +
      ∑ a, (P (Astar ⁻¹' {a})).toReal * (U a - L a) := by
  -- pointwise decomposition of `μU_{A*}`
  have hdec : ∀ ω, μU (Astar ω) ω = ∑ a, (Astar ⁻¹' {a}).indicator (fun ω => μU a ω) ω := by
    intro ω
    rw [Finset.sum_eq_single (Astar ω)]
    · simp [Set.indicator_apply]
    · intro b _ hb
      simp [Set.indicator_apply, Ne.symm hb]
    · simp
  have hmeas : ∀ a, MeasurableSet (Astar ⁻¹' {a}) := fun a => hA (measurableSet_singleton a)
  have hind : ∀ a, Integrable ((Astar ⁻¹' {a}).indicator (fun ω => μU a ω)) P :=
    fun a => (hU a).indicator (hmeas a)
  have hpt : ∀ ω, μU (Astar ω) ω ≤
      ∑ a, (Astar ⁻¹' {a}).indicator (fun _ => U a) ω + ∑ a, max (μU a ω - U a) 0 := by
    intro ω
    have e1 : ∑ a, (Astar ⁻¹' {a}).indicator (fun _ => U a) ω = U (Astar ω) := by
      rw [Finset.sum_eq_single (Astar ω)]
      · simp [Set.indicator_apply]
      · intro b _ hb
        simp [Set.indicator_apply, Ne.symm hb]
      · simp
    rw [e1]
    have : max (μU (Astar ω) ω - U (Astar ω)) 0 ≤ ∑ a, max (μU a ω - U a) 0 :=
      Finset.single_le_sum (f := fun a => max (μU a ω - U a) 0) (fun a _ => le_max_right _ _)
        (Finset.mem_univ _)
    have := le_max_left (μU (Astar ω) ω - U (Astar ω)) 0
    linarith
  have hIU : Integrable (fun ω => μU (Astar ω) ω) P := by
    have : (fun ω => μU (Astar ω) ω) =
        fun ω => ∑ a, (Astar ⁻¹' {a}).indicator (fun ω => μU a ω) ω := funext hdec
    rw [this]; exact integrable_finset_sum _ fun a _ => hind a
  have hpos : ∀ a, Integrable (fun ω => max (μU a ω - U a) 0) P :=
    fun a => ((hU a).sub (integrable_const _)).pos_part
  have hIconst : ∀ a, Integrable ((Astar ⁻¹' {a}).indicator (fun _ : Ω => U a)) P :=
    fun a => (integrable_const (U a)).indicator (hmeas a)
  have h1 : ∫ ω, μU (Astar ω) ω ∂P ≤
      ∑ a, (P (Astar ⁻¹' {a})).toReal * U a + ∑ a, ∫ ω, max (μU a ω - U a) 0 ∂P := by
    calc ∫ ω, μU (Astar ω) ω ∂P
        ≤ ∫ ω, (∑ a, (Astar ⁻¹' {a}).indicator (fun _ => U a) ω +
            ∑ a, max (μU a ω - U a) 0) ∂P :=
          integral_mono hIU ((integrable_finset_sum _ fun a _ => hIconst a).add
            (integrable_finset_sum _ fun a _ => hpos a)) hpt
      _ = _ := by
          rw [integral_add (integrable_finset_sum _ fun a _ => hIconst a)
            (integrable_finset_sum _ fun a _ => hpos a), integral_finset_sum _ fun a _ => hIconst a,
            integral_finset_sum _ fun a _ => hpos a]
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [integral_indicator_const _ (hmeas a), smul_eq_mul, measureReal_def]
  have h2 : ∀ b, L b - ∫ ω, max (L b - μL b ω) 0 ∂P ≤ ∫ ω, μL b ω ∂P := by
    intro b
    have hp : Integrable (fun ω => max (L b - μL b ω) 0) P :=
      ((integrable_const _).sub (hL b)).pos_part
    have : ∫ ω, (L b - max (L b - μL b ω) 0) ∂P ≤ ∫ ω, μL b ω ∂P :=
      integral_mono ((integrable_const _).sub hp) (hL b) fun ω => by
        have := le_max_left (L b - μL b ω) 0
        linarith
    rwa [integral_sub (integrable_const _) hp, integral_const, probReal_univ,
      one_smul] at this
  have h3 : ∑ b, (P (Astar ⁻¹' {b})).toReal * (L b - ∫ ω, max (L b - μL b ω) 0 ∂P) ≤
      ∑ b, (P (Astar ⁻¹' {b})).toReal * ∫ ω, μL b ω ∂P :=
    Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h2 b) ENNReal.toReal_nonneg
  have e3 : ∑ b, (P (Astar ⁻¹' {b})).toReal * (L b - ∫ ω, max (L b - μL b ω) 0 ∂P) =
      ∑ b, (P (Astar ⁻¹' {b})).toReal * L b -
        ∑ b, (P (Astar ⁻¹' {b})).toReal * ∫ ω, max (L b - μL b ω) 0 ∂P := by
    rw [← Finset.sum_sub_distrib]; congr 1; funext b; ring
  have e4 : ∑ a, (P (Astar ⁻¹' {a})).toReal * (U a - L a) =
      ∑ a, (P (Astar ⁻¹' {a})).toReal * U a - ∑ a, (P (Astar ⁻¹' {a})).toReal * L a := by
    rw [← Finset.sum_sub_distrib]; congr 1; funext b; ring
  rw [e3] at h3
  rw [e4]
  linarith

end InfoRelaxTS.Gap

open InfoRelaxTS.Gap in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {K : ℕ} (Astar : Ω → Fin K) (hA : Measurable Astar)
    (μU μL : Fin K → Ω → ℝ) (hU : ∀ a, Integrable (μU a) P) (hL : ∀ a, Integrable (μL a) P)
    (U L : Fin K → ℝ) :
    ∫ ω, μU (Astar ω) ω ∂P - ∑ b, (P (Astar ⁻¹' {b})).toReal * ∫ ω, μL b ω ∂P ≤
      ∑ a, ∫ ω, max (μU a ω - U a) 0 ∂P +
      ∑ b, (P (Astar ⁻¹' {b})).toReal * ∫ ω, max (L b - μL b ω) 0 ∂P +
      ∑ a, (P (Astar ⁻¹' {a})).toReal * (U a - L a) :=
  InfoRelaxTS.Gap.lemma7_step P Astar hA μU μL hU hL U L
