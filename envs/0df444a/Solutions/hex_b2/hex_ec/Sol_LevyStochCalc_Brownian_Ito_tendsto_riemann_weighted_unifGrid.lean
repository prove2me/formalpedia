-- Prove2me | solution 1 for LevyStochCalc.Brownian.Ito.tendsto_riemann_weighted_unifGrid
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T12:45:31.139491+00:00
-- url     : https://prove2.me/submissions/5677653f-6836-4a8f-bcaa-a74907aae1b5

import Definitions.hex_47.hex_e5.Def_LevyStochCalc_Brownian_ItoFormulaGrid_F000
import Theorems.hex_5f.hex_68.Thm_LevyStochCalc_abs_riemann_weighted_sub_integral_le
namespace LevyStochCalc.Brownian.Ito
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
universe u
variable {Ω : Type u} [MeasurableSpace Ω]
section RiemannLimit
theorem _root_.solution {g h : ℝ → ℝ} (hgc : Continuous g)
    (hh : Measurable h) {M : ℝ} (hM0 : 0 ≤ M) (hhM : ∀ s, |h s| ≤ M) {T : ℝ} (hT : 0 < T) :
    Filter.Tendsto (fun m : ℕ => ∑ i ∈ Finset.range m,
        g (unifGrid T m i) * ∫ s in unifGrid T m i..unifGrid T m (i + 1), h s)
      Filter.atTop (nhds (∫ s in (0 : ℝ)..T, g s * h s)) := by
  obtain ⟨Kg, hKg⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hgc.continuousOn
  have hgb : ∀ s ∈ Set.Icc (0 : ℝ) T, |g s| ≤ Kg := fun s hs => by
    simpa [Real.norm_eq_abs] using hKg s hs
  rw [Metric.tendsto_atTop]
  intro ε' hε'
  have hMT1 : (0 : ℝ) < M * T + 1 := by positivity
  set ε : ℝ := ε' / (2 * (M * T + 1)) with hεdef
  have hε0 : 0 < ε := by positivity
  obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : ℝ)) (b := T)).uniformContinuousOn_of_continuous
      hgc.continuousOn) ε hε0
  obtain ⟨N, hN⟩ := exists_nat_gt (T / δ)
  refine ⟨max N 1, fun m hm => ?_⟩
  have hm1 : 1 ≤ m := le_trans (le_max_right N 1) hm
  have hm0 : m ≠ 0 := Nat.one_le_iff_ne_zero.mp hm1
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  have hmesh : T / (m : ℝ) < δ := by
    have hNm : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left N 1) hm)
    have h1 : T / δ < (m : ℝ) := lt_of_lt_of_le hN hNm
    rw [div_lt_iff₀ hmR]
    rw [div_lt_iff₀ hδ0] at h1
    linarith
  have hgmod : ∀ x ∈ Set.Icc (0 : ℝ) T, ∀ y ∈ Set.Icc (0 : ℝ) T,
      |x - y| ≤ T / (m : ℝ) → |g x - g y| ≤ ε := by
    intro x hx y hy hxy
    have hdist : dist x y < δ := lt_of_le_of_lt (by simpa [Real.dist_eq] using hxy) hmesh
    exact le_of_lt (by simpa [Real.dist_eq] using hδ x hx y hy hdist)
  have hbound := abs_riemann_weighted_sub_integral_le (T := T) (ε := ε) (δ := T / (m : ℝ))
    (M := M) (Kg := Kg) hε0.le hgc hh hhM hgb hgmod (unifGrid T m)
    (unifGrid_zero T m) (unifGrid_self hm0)
    (fun i _ => (unifGrid_lt_succ hT hm0 i).le)
    (fun i _ => le_of_eq (unifGrid_succ_sub hm0 i))
    (fun i _ => ⟨unifGrid_nonneg hT.le m i, unifGrid_le hT.le (by omega) hm0⟩)
  rw [Real.dist_eq]
  refine lt_of_le_of_lt hbound ?_
  have hlt : ε * (M * T) < ε' := by
    rw [hεdef]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (M * T + 1))]
    nlinarith [mul_nonneg hM0 hT.le]
  calc ε * M * T = ε * (M * T) := by ring
    _ < ε' := hlt
end RiemannLimit
section ItoIncrement
variable {P : Measure Ω} [IsProbabilityMeasure P] (W : LevyStochCalc.Brownian.BrownianMotion P)
  (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (hℱ : IsBrownianFiltration W ℱ)
  (H : Ω → ℝ → ℝ) (hm : Measurable (Function.uncurry H))
  (hp : Probability.ProgressivelyMeasurable ℱ H)
  (hq : ∀ T, 0 < T → ∫⁻ ω, ∫⁻ s in Set.Icc (0 : ℝ) T,
    (‖H ω s‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤)
  {C : ℝ} (hC0 : 0 ≤ C) (hCH : ∀ ω s, |H ω s| ≤ C)
end ItoIncrement
end LevyStochCalc.Brownian.Ito
