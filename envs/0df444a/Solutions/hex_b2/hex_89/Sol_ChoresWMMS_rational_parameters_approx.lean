-- Prove2me | solution 1 for ChoresWMMS.rational_parameters_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:18:54.297978+00:00
-- url     : https://prove2.me/submissions/a984f93f-0c82-44e4-8340-6f3f19a452ef

import Mathlib

open Real

namespace ChoresWMMS.RPA

noncomputable def f (p : ℝ × ℝ) : ℝ :=
  p.1 + (1 + Real.log (p.2 / p.1)) / ((1 + Real.log p.1) / p.1 - 1 / p.2)

lemma den_pos {ρ r : ℝ} (h1 : 1 < ρ) (h2 : ρ < r) : 0 < (1 + Real.log ρ) / ρ - 1 / r := by
  have hρ : 0 < ρ := by linarith
  have hl : 0 < Real.log ρ := Real.log_pos h1
  have a : 1 / r < 1 / ρ := one_div_lt_one_div_of_lt hρ h2
  have b : 1 / ρ < (1 + Real.log ρ) / ρ := div_lt_div_of_pos_right (by linarith) hρ
  linarith

lemma num_pos {ρ r : ℝ} (h1 : 1 < ρ) (h2 : ρ < r) : 0 < 1 + Real.log (r / ρ) := by
  have : 0 < Real.log (r / ρ) := Real.log_pos (by rw [lt_div_iff₀ (by linarith)]; linarith)
  linarith

lemma f_contAt {p : ℝ × ℝ} (h1 : 1 < p.1) (h2 : p.1 < p.2) : ContinuousAt f p := by
  have hρ : p.1 ≠ 0 := by linarith
  have hr : p.2 ≠ 0 := by linarith
  have hq : p.2 / p.1 ≠ 0 := div_ne_zero hr hρ
  have hd := (den_pos h1 h2).ne'
  unfold f
  apply ContinuousAt.add continuousAt_fst
  refine ContinuousAt.div (f := fun q : ℝ × ℝ => 1 + Real.log (q.2 / q.1))
    (g := fun q : ℝ × ℝ => (1 + Real.log q.1) / q.1 - 1 / q.2) ?_ ?_ hd
  · fun_prop (disch := assumption)
  · fun_prop (disch := assumption)

end ChoresWMMS.RPA

open ChoresWMMS.RPA

theorem solution (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ r βh δ : ℚ, (1 : ℝ) < ρ ∧ (ρ : ℝ) < r ∧ 0 < (δ : ℝ) ∧
      (1 + Real.log ((r : ℝ) / ρ)) / ((1 + Real.log (ρ : ℝ)) / ρ - 1 / (r : ℝ)) < βh ∧
      ((βh : ℝ) + ρ) * (1 + δ) <
        sInf ((fun p : ℝ × ℝ => p.1 + (1 + Real.log (p.2 / p.1)) / ((1 + Real.log p.1) / p.1 - 1 / p.2)) ''
          {p : ℝ × ℝ | 1 < p.1 ∧ p.1 < p.2}) + ε := by
  set S := (fun p : ℝ × ℝ => p.1 + (1 + Real.log (p.2 / p.1)) / ((1 + Real.log p.1) / p.1 - 1 / p.2)) ''
          {p : ℝ × ℝ | 1 < p.1 ∧ p.1 < p.2} with hS
  set A := sInf S
  have hne : S.Nonempty := ⟨_, ⟨((2:ℝ), (3:ℝ)), ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  obtain ⟨a, ⟨p0, ⟨hp1, hp2⟩, rfl⟩, ha⟩ := exists_lt_of_csInf_lt hne (show A < A + ε / 2 by linarith)
  have hc := f_contAt hp1 hp2
  have hev : ∀ᶠ p in nhds p0, f p < A + 3 * ε / 4 :=
    hc.eventually (gt_mem_nhds (show f p0 < A + 3 * ε / 4 by
      show p0.1 + _ < _; linarith))
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨q1, hq1a, hq1b⟩ := exists_rat_btwn (show p0.1 < min (p0.1 + η) p0.2 by
    apply lt_min <;> linarith)
  obtain ⟨q2, hq2a, hq2b⟩ := exists_rat_btwn (show p0.2 < p0.2 + η by linarith)
  have hq1c : (q1 : ℝ) < p0.1 + η := lt_of_lt_of_le hq1b (min_le_left _ _)
  have hq1d : (q1 : ℝ) < p0.2 := lt_of_lt_of_le hq1b (min_le_right _ _)
  have h1 : (1 : ℝ) < q1 := by linarith
  have h2 : (q1 : ℝ) < q2 := by linarith
  have hdist : dist ((q1 : ℝ), (q2 : ℝ)) p0 < η := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    constructor <;> rw [abs_lt] <;> constructor <;> linarith
  have hfq := hball hdist
  simp only [f] at hfq
  set β := (1 + Real.log ((q2 : ℝ) / q1)) / ((1 + Real.log (q1 : ℝ)) / q1 - 1 / (q2 : ℝ)) with hβ
  have hβ0 : 0 < β := div_pos (num_pos h1 h2) (den_pos h1 h2)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show β < A + 3 * ε / 4 - q1 by linarith)
  have hpos : 0 < (b : ℝ) + q1 := by linarith
  obtain ⟨d, hd1, hd2⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 4 / ((b : ℝ) + q1) by positivity)
  refine ⟨q1, q2, b, d, h1, h2, hd1, hb1, ?_⟩
  have : ((b : ℝ) + q1) * d < ε / 4 := by
    rw [lt_div_iff₀ hpos] at hd2; linarith
  nlinarith
