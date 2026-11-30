-- Prove2me | solution 1 for ThinningSprinkling306.ToughCycles.robust_toughness_sampling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:48:12.868405+00:00
-- url     : https://prove2.me/submissions/2c4fdb43-b0d1-4f3f-bb92-95d732303902

import Theorems.hex_17.hex_e3.Thm_ThinningSprinkling306_ToughCycles_thinning_obstruction
import Theorems.hex_cc.hex_0f.Thm_ThinningSprinkling306_ToughCycles_sprinkling_obstruction_bound

open Filter
open ThinningSprinkling306.ToughCycles

lemma sample_compl {n : ℕ} (p : ℝ) (E : Finset (Fin n) → Prop) :
    sampleProbability p E + sampleProbability p (fun W => ¬ E W) = 1 := by
  classical
  unfold sampleProbability
  have hm : MeasurableSet {S : Set (Fin n) | E S.toFinset} := (Set.toFinite _).measurableSet
  have := MeasureTheory.measureReal_add_measureReal_compl (μ := ProbabilityTheory.setBernoulli
    (Set.univ : Set (Fin n)) (probabilityParameter p)) hm
  rw [MeasureTheory.probReal_univ] at this
  convert this using 2
  rfl

theorem solution :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ (n : ℕ → ℕ) (G : (j : ℕ) → SimpleGraph (Fin (n j))) (p t : ℕ → ℝ),
        Tendsto n atTop atTop →
        (∀ j, p j ∈ Set.Icc (0 : ℝ) 1) →
        (∀ᶠ j in atTop, Tough (G j) (t j)) →
        Tendsto (fun j => p j ^ 2 * t j / Real.log (n j : ℝ)) atTop atTop →
        ∀ᶠ j in atTop,
          1 - (2 : ℝ) ^ (-(b * p j ^ 2 * t j)) ≤
            sampleProbability (p j)
              (fun W => ToughOn (G j) W (a * p j ^ 2 * t j)) := by
  obtain ⟨ε, hε, hbound⟩ := sprinkling_obstruction_bound
  refine ⟨ε, ε, hε, hε, ?_⟩
  intro n G p t hn hp hG hpt
  have hlog : ∀ᶠ j in atTop, (1 : ℝ) ≤ Real.log (n j : ℝ) := by
    have : Tendsto (fun j => Real.log (n j : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
    exact this.eventually_ge_atTop 1
  have hscale : ∀ᶠ j in atTop, 2 ≤ ε * p j ^ 2 * t j := by
    filter_upwards [hpt.eventually_ge_atTop (2 / ε), hlog] with j h1 h2
    have hl : 0 < Real.log (n j : ℝ) := by linarith
    rw [le_div_iff₀ hl] at h1
    have : 2 / ε ≤ p j ^ 2 * t j := by nlinarith [div_pos two_pos hε]
    rw [div_le_iff₀ hε] at this
    linarith
  filter_upwards [hbound n G p t hn hp hG hpt, hscale, hG] with j hb hs hGj
  by_contra hcon
  push Not at hcon
  have hc := sample_compl (p j) (fun W => ToughOn (G j) W (ε * p j ^ 2 * t j))
  have hfail : (2 : ℝ) ^ (-(ε * p j ^ 2 * t j)) ≤
      sampleProbability (p j) (fun W => ¬ ToughOn (G j) W (ε * p j ^ 2 * t j)) := by
    linarith
  obtain ⟨k, hk, hk2⟩ := thinning_obstruction (G j) ε (p j) (t j) hε (hp j) hGj hs hfail
  have := hb k hk
  linarith
