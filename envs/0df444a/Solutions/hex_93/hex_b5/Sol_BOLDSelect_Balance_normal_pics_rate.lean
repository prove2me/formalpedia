-- Prove2me | solution 1 for BOLDSelect.Balance.normal_pics_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:25:26.680699+00:00
-- url     : https://prove2.me/submissions/8654e7bd-e8c5-4083-b687-79ca4e94b2cc

import Mathlib
import Theorems.hex_24.hex_22.Thm_BOLDSelect_Balance_normal_pairwise_ldp
import Theorems.hex_f3.hex_ab.Thm_BOLDSelect_Balance_pics_rate_eq_min_pairwise

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (μ : Fin M → ℝ) (lam2 α : Fin M → ℝ≥0)
    (hlam : ∀ x, lam2 x ≠ 0) (hα : ∀ x, α x ≠ 0)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar) (hne : ∃ x, x ≠ xstar)
    (θ : ℕ → Fin M → Ω → ℝ) (hmeas : ∀ n x, Measurable (θ n x))
    (hind : ∀ n, iIndepFun (θ n) P)
    (hlaw : ∀ n x, P.map (θ n x) = gaussianReal (μ x) (lam2 x / (α x * n))) :
    Tendsto (fun n : ℕ => -Real.log (P.real {ω | ∃ x, x ≠ xstar ∧ θ n xstar ω < θ n x ω}) / n)
      atTop (𝓝 (⨅ x : {x : Fin M // x ≠ xstar},
        (μ xstar - μ x) ^ 2 / (2 * ((lam2 xstar : ℝ) / α xstar + (lam2 x : ℝ) / α x)))) := by
  obtain ⟨x0, hx0⟩ := hne
  have : Nonempty {x : Fin M // x ≠ xstar} := ⟨⟨x0, hx0⟩⟩
  set v : Fin M → ℝ≥0 := fun x => lam2 x / α x with hv
  have hv0 : ∀ x, v x ≠ 0 := fun x => div_ne_zero (hlam x) (hα x)
  -- the law of the difference `θ_{x*} - θ_x`
  have hdiff : ∀ n : ℕ, ∀ x, x ≠ xstar →
      P.map (fun ω => θ n xstar ω - θ n x ω) =
        gaussianReal (μ xstar - μ x) ((v xstar + v x) / n) := by
    intro n x hx
    have hI : IndepFun (θ n xstar) (fun ω => -θ n x ω) P :=
      ((hind n).indepFun (Ne.symm hx)).comp measurable_id measurable_neg
    have hneg : P.map (fun ω => -θ n x ω) = gaussianReal (-μ x) (lam2 x / (α x * n)) := by
      have : (fun ω => -θ n x ω) = (fun y : ℝ => -y) ∘ θ n x := rfl
      rw [this, ← Measure.map_map measurable_neg (hmeas n x), hlaw n x, gaussianReal_map_neg]
    have := gaussianReal_add_gaussianReal_of_indepFun hI (hlaw n xstar) hneg
    have e1 : (θ n xstar + fun ω => -θ n x ω) = fun ω => θ n xstar ω - θ n x ω := by
      funext ω; simp [sub_eq_add_neg]
    rw [e1] at this
    rw [this, ← sub_eq_add_neg]
    congr 1
    simp only [hv, div_div, add_div]
  -- pairwise error probabilities
  set p : {x : Fin M // x ≠ xstar} → ℕ → ℝ :=
    fun x n => P.real {ω | θ n xstar ω < θ n x.1 ω} with hp
  have hpeq : ∀ x : {x : Fin M // x ≠ xstar}, ∀ n,
      p x n = (gaussianReal (μ xstar - μ x.1) ((v xstar + v x.1) / n)).real (Iio 0) := by
    intro x n
    rw [← hdiff n x.1 x.2, measureReal_def,
      Measure.map_apply (show Measurable (fun ω => θ n xstar ω - θ n x.1 ω) from
        (hmeas n xstar).sub (hmeas n x.1)) measurableSet_Iio, hp]
    simp only [measureReal_def]
    congr 2
    ext ω; simp [sub_neg]
  have hr : ∀ x : {x : Fin M // x ≠ xstar}, Tendsto (fun n : ℕ => -Real.log (p x n) / n) atTop
      (𝓝 ((μ xstar - μ x.1) ^ 2 / (2 * ((lam2 xstar : ℝ) / α xstar + (lam2 x.1 : ℝ) / α x.1)))) := by
    intro x
    have hm : 0 < μ xstar - μ x.1 := sub_pos.2 (hxstar x.1 x.2)
    have hs : v xstar + v x.1 ≠ 0 := by
      intro h; exact hv0 xstar (le_antisymm (h ▸ le_self_add) (zero_le))
    have := normal_pairwise_ldp (μ xstar - μ x.1) hm (v xstar + v x.1) hs
    simp_rw [hpeq]
    convert this using 3
    simp [hv]
  have hpos : ∀ x : {x : Fin M // x ≠ xstar}, ∀ᶠ n in atTop, 0 < p x n := by
    intro x
    have hm : 0 < μ xstar - μ x.1 := sub_pos.2 (hxstar x.1 x.2)
    have hL : 0 < (μ xstar - μ x.1) ^ 2 / (2 * ((lam2 xstar : ℝ) / α xstar + (lam2 x.1 : ℝ) / α x.1)) := by
      have h1 : (0 : ℝ) < lam2 xstar := by exact_mod_cast (pos_iff_ne_zero.2 (hlam xstar))
      have h2 : (0 : ℝ) < α xstar := by exact_mod_cast (pos_iff_ne_zero.2 (hα xstar))
      have h3 : (0 : ℝ) ≤ (lam2 x.1 : ℝ) / α x.1 := by positivity
      have : 0 < (lam2 xstar : ℝ) / α xstar := div_pos h1 h2
      positivity
    filter_upwards [(hr x).eventually (lt_mem_nhds hL)] with n hn
    have hnn : 0 ≤ p x n := measureReal_nonneg
    refine lt_of_le_of_ne hnn fun h0 => ?_
    rw [← h0, Real.log_zero] at hn
    simp at hn
  have hlow : ∀ x : {x : Fin M // x ≠ xstar}, ∀ᶠ n in atTop,
      p x n ≤ P.real {ω | ∃ x, x ≠ xstar ∧ θ n xstar ω < θ n x ω} := by
    intro x
    exact Eventually.of_forall fun n => measureReal_mono fun ω hω => ⟨x.1, x.2, hω⟩
  have hup : ∀ᶠ n in atTop, P.real {ω | ∃ x, x ≠ xstar ∧ θ n xstar ω < θ n x ω} ≤ ∑ x, p x n := by
    refine Eventually.of_forall fun n => ?_
    have hset : {ω | ∃ x, x ≠ xstar ∧ θ n xstar ω < θ n x ω} =
        ⋃ x : {x : Fin M // x ≠ xstar}, {ω | θ n xstar ω < θ n x.1 ω} := by
      ext ω; simp
    rw [hset]
    exact measureReal_iUnion_fintype_le _
  exact pics_rate_eq_min_pairwise p _ _ hpos hlow hup hr


