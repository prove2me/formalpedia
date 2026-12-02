-- Prove2me | solution 1 for BOLDSelect.Balance.pairwise_ldp_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:15:54.480176+00:00
-- url     : https://prove2.me/submissions/8ec5c38d-cd1f-4923-b4c9-c4196c83ac02

import Theorems.hex_18.hex_b8.Thm_BOLDSelect_Balance_pairwise_eventual_lower_bound

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

lemma cr7_atTop (m : ℕ → ℕ) (α : ℝ) (hα : 0 < α)
    (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 α)) : Tendsto m atTop atTop := by
  have h := hm.pos_mul_atTop hα tendsto_natCast_atTop_atTop
  have h' : Tendsto (fun n => (m n : ℝ)) atTop atTop := by
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  exact tendsto_natCast_atTop_iff.mp h'

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (x y : Fin M) (hxy : x ≠ y) (l₁ l₂ : ℝ)
    (hl₁ : l₁ ∈ interior (integrableExpSet id (F x)))
    (hl₂ : l₂ ∈ interior (integrableExpSet id (F y))) (δ : ℝ) (hδ : 0 < δ)
    (hv : deriv (cgf id (F x)) l₁ + 2 * δ ≤ deriv (cgf id (F y)) l₂)
    (m₁ m₂ : ℕ → ℕ) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hm₁ : Tendsto (fun n => (m₁ n : ℝ) / n) atTop (𝓝 α₁))
    (hm₂ : Tendsto (fun n => (m₂ n : ℝ) / n) atTop (𝓝 α₂)) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp (-(n * (α₁ * (l₁ * deriv (cgf id (F x)) l₁ - cgf id (F x) l₁ +
          |l₁| * δ) + α₂ * (l₂ * deriv (cgf id (F y)) l₂ - cgf id (F y) l₂ + |l₂| * δ) + η)))) ≤
        P {ω | (∑ k ∈ Finset.range (m₁ n), W x k ω) / (m₁ n) ≤
          (∑ k ∈ Finset.range (m₂ n), W y k ω) / (m₂ n)} := by
  set c₁ := l₁ * deriv (cgf id (F x)) l₁ - cgf id (F x) l₁ + |l₁| * δ with hc₁
  set c₂ := l₂ * deriv (cgf id (F y)) l₂ - cgf id (F y) l₂ + |l₂| * δ with hc₂
  set ε := η / (2 * (α₁ + α₂ + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hsmall : α₁ * (c₁ + ε) + α₂ * (c₂ + ε) < α₁ * c₁ + α₂ * c₂ + η := by
    have h1 : ε * (2 * (α₁ + α₂ + 1)) = η := by
      rw [hε]; field_simp
    nlinarith
  have hlim : Tendsto (fun n : ℕ => (m₁ n : ℝ) / n * (c₁ + ε) + (m₂ n : ℝ) / n * (c₂ + ε))
      atTop (𝓝 (α₁ * (c₁ + ε) + α₂ * (c₂ + ε))) :=
    (hm₁.mul_const _).add (hm₂.mul_const _)
  have e1 := hlim.eventually_lt_const hsmall
  have e2 := pairwise_eventual_lower_bound P F W hW x y hxy l₁ l₂ hl₁ hl₂ δ hδ hv m₁ m₂
    (cr7_atTop m₁ α₁ hα₁ hm₁) (cr7_atTop m₂ α₂ hα₂ hm₂) ε hε0
  filter_upwards [e1, e2, eventually_gt_atTop 0] with n h1 h2 hn
  refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) h2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := mul_lt_mul_of_pos_left h1 hn'
  have hrw : (n : ℝ) * ((m₁ n : ℝ) / n * (c₁ + ε) + (m₂ n : ℝ) / n * (c₂ + ε)) =
      m₁ n * (c₁ + ε) + m₂ n * (c₂ + ε) := by
    field_simp
  rw [hrw] at this
  have e : m₁ n * (c₁ + ε) + m₂ n * (c₂ + ε) =
      m₁ n * (l₁ * deriv (cgf id (F x)) l₁ - cgf id (F x) l₁ + |l₁| * δ + ε) +
        m₂ n * (l₂ * deriv (cgf id (F y)) l₂ - cgf id (F y) l₂ + |l₂| * δ + ε) := by
    rw [hc₁, hc₂]
  rw [← e]
  linarith


