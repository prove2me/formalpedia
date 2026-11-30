-- Prove2me | solution 1 for MetricTSPSublinear.neighbor_count_sampling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:13:15.190778+00:00
-- url     : https://prove2.me/submissions/a37e471d-4bc1-454f-89da-fb73347a6a3a

import Mathlib

open MeasureTheory ProbabilityTheory Finset

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (k : ℕ) (hk : 0 < k) (B : ℕ → Ω → ℝ)
    (Ucard Acard p Ustar ε : ℝ) (hU : 0 < Ustar) (hε : 0 < ε)
    (hind : ProbabilityTheory.iIndepFun B P) (hmeas : ∀ i, Measurable (B i))
    (hbin : ∀ i ω, B i ω = 0 ∨ B i ω = 1)
    (hmean : ∀ i, ∫ ω, B i ω ∂P = p) (hp : Ucard * p = Acard) :
    P.real {ω | ε * Ustar / 16 ≤ |Ucard / k * (∑ i ∈ Finset.range k, B i ω) - Acard|}
      ≤ 256 * Ucard * Acard / (k * ε ^ 2 * Ustar ^ 2) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hB01 : ∀ i ω, 0 ≤ B i ω ∧ B i ω ≤ 1 := by
    intro i ω; rcases hbin i ω with h | h <;> rw [h] <;> norm_num
  have hBsq : ∀ i, (B i) ^ 2 = B i := by
    intro i; funext ω; rcases hbin i ω with h | h <;> simp [h]
  have hBmem : ∀ i, MemLp (B i) 2 P := fun i =>
    MemLp.of_bound (hmeas i).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hB01 i ω])
  have hBint : ∀ i, Integrable (B i) P := fun i => (hBmem i).integrable one_le_two
  have hvarB : ∀ i, variance (B i) P ≤ p := by
    intro i
    have := variance_le_expectation_sq (μ := P) (hmeas i).aestronglyMeasurable
    rw [hBsq i, hmean i] at this; exact this
  set S : Ω → ℝ := ∑ i ∈ range k, B i with hS
  have hSapp : ∀ ω, S ω = ∑ i ∈ range k, B i ω := fun ω => by simp [hS]
  have hSmem : MemLp S 2 P := memLp_finsetSum' _ fun i _ => hBmem i
  have hvarS : variance S P ≤ k * p := by
    rw [hS, IndepFun.variance_sum (fun i _ => hBmem i)
      (fun i _ j _ hij => hind.indepFun hij)]
    calc ∑ i ∈ range k, variance (B i) P ≤ ∑ i ∈ range k, p := sum_le_sum fun i _ => hvarB i
      _ = k * p := by simp
  set c : ℝ := Ucard / k with hc
  set E : Ω → ℝ := fun ω => c * S ω with hE
  have hEmem : MemLp E 2 P := hSmem.const_mul c
  have hmeanE : P[E] = Acard := by
    simp only [hE]
    rw [integral_const_mul, show (∫ a, S a ∂P) = ∫ a, (∑ i ∈ range k, B i a) ∂P from by simp only [hSapp],
      integral_finsetSum _ fun i _ => hBint i]
    simp only [hmean, sum_const, card_range, nsmul_eq_mul]
    rw [hc, ← hp]; field_simp
  have hvarE : variance E P ≤ c ^ 2 * (k * p) := by
    rw [hE, variance_const_mul]
    exact mul_le_mul_of_nonneg_left hvarS (sq_nonneg _)
  set t : ℝ := ε * Ustar / 16 with ht
  have ht0 : 0 < t := by positivity
  have hcheb := meas_ge_le_variance_div_sq hEmem ht0
  rw [hmeanE] at hcheb
  have hset : {ω | t ≤ |Ucard / k * (∑ i ∈ range k, B i ω) - Acard|} = {ω | t ≤ |E ω - Acard|} := by
    ext ω; simp [hE, hc, hSapp]
  rw [hset]
  have hvn : 0 ≤ variance E P / t ^ 2 := div_nonneg (variance_nonneg _ _) (sq_nonneg _)
  calc P.real {ω | t ≤ |E ω - Acard|} ≤ variance E P / t ^ 2 :=
        ENNReal.toReal_le_of_le_ofReal hvn hcheb
    _ ≤ c ^ 2 * (k * p) / t ^ 2 := div_le_div_of_nonneg_right hvarE (sq_nonneg _)
    _ = 256 * Ucard * Acard / (k * ε ^ 2 * Ustar ^ 2) := by
        rw [hc, ht, ← hp]; field_simp; ring
