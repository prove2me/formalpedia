-- Prove2me | solution 1 for BramsonQueueing.Fluid.lemma_4_13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:44:14.305545+00:00
-- url     : https://prove2.me/submissions/97f1ddbe-4187-4565-83d0-e757e1c719b6

import Definitions.hex_a6.hex_6f.Def_BramsonQueueing_Fluid_Renewal

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace BQ3_L13

set_option linter.unusedSectionVars false

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ξ : ℕ → Ω → ℝ}

lemma chernoff_pt (θ t : ℝ) (hθ : 0 ≤ θ) (n : ℕ) (ω : Ω) :
    ({ω | ∑ i ∈ Finset.range n, ξ i ω ≤ t}.indicator (1 : Ω → ℝ≥0∞) ω) ≤
      ENNReal.ofReal (Real.exp (θ * t)) *
        ∏ i ∈ Finset.range n, ENNReal.ofReal (Real.exp (-θ * ξ i ω)) := by
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  by_cases h : ∑ i ∈ Finset.range n, ξ i ω ≤ t
  · rw [Set.indicator_of_mem (by simpa using h)]
    simp only [Pi.one_apply]
    rw [ENNReal.one_le_ofReal]
    apply Real.one_le_exp
    have : ∑ i ∈ Finset.range n, -θ * ξ i ω = -θ * ∑ i ∈ Finset.range n, ξ i ω := by
      rw [Finset.mul_sum]
    rw [this]; nlinarith
  · rw [Set.indicator_of_notMem (by simpa using h)]; exact zero_le

lemma chernoff (hmeas : ∀ n, Measurable (ξ n)) (hind : iIndepFun ξ μ)
    (hid : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ) (θ t : ℝ) (hθ : 0 ≤ θ) (n : ℕ) :
    μ {ω | ∑ i ∈ Finset.range n, ξ i ω ≤ t} ≤
      ENNReal.ofReal (Real.exp (θ * t)) *
        (∫⁻ ω, ENNReal.ofReal (Real.exp (-θ * ξ 0 ω)) ∂μ) ^ n := by
  have hS : MeasurableSet {ω | ∑ i ∈ Finset.range n, ξ i ω ≤ t} :=
    measurableSet_le (Finset.measurable_sum _ (fun i _ => hmeas i)) measurable_const
  set g : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-θ * x)) with hg
  have hgm : Measurable g := by
    simp only [hg]; fun_prop
  have hX : iIndepFun (fun i => g ∘ ξ i) μ := hind.comp (fun _ => g) (fun _ => hgm)
  have hXm : ∀ i, Measurable (g ∘ ξ i) := fun i => hgm.comp (hmeas i)
  have hprod := lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range n) _ hX hXm
  have heq : ∀ i, ∫⁻ ω, (g ∘ ξ i) ω ∂μ = ∫⁻ ω, ENNReal.ofReal (Real.exp (-θ * ξ 0 ω)) ∂μ :=
    fun i => ((hid i).comp hgm).lintegral_eq
  calc μ {ω | ∑ i ∈ Finset.range n, ξ i ω ≤ t}
      = ∫⁻ ω, {ω | ∑ i ∈ Finset.range n, ξ i ω ≤ t}.indicator 1 ω ∂μ :=
        (lintegral_indicator_one hS).symm
    _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * t)) *
          ∏ i ∈ Finset.range n, (g ∘ ξ i) ω ∂μ :=
        lintegral_mono (fun ω => chernoff_pt θ t hθ n ω)
    _ = ENNReal.ofReal (Real.exp (θ * t)) * ∫⁻ ω, ∏ i ∈ Finset.range n, (g ∘ ξ i) ω ∂μ :=
        lintegral_const_mul _ (Finset.measurable_prod _ (fun i _ => hXm i))
    _ = _ := by
        rw [hprod, Finset.prod_congr rfl (fun i _ => heq i), Finset.prod_const,
          Finset.card_range]

lemma mgf_bound (hpos : ∀ᵐ ω ∂μ, 0 < ξ 0 ω) (hm0 : Measurable (ξ 0)) (θ δ : ℝ) (hθ : 0 ≤ θ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-θ * ξ 0 ω)) ∂μ ≤
      ENNReal.ofReal (1 - μ.real {ω | δ < ξ 0 ω} +
        Real.exp (-θ * δ) * μ.real {ω | δ < ξ 0 ω}) := by
  set B := {ω | δ < ξ 0 ω} with hB
  have hBm : MeasurableSet B := measurableSet_lt measurable_const hm0
  set p := μ.real B
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := measureReal_le_one
  have hpt : ∀ᵐ ω ∂μ, ENNReal.ofReal (Real.exp (-θ * ξ 0 ω)) ≤
      Bᶜ.indicator 1 ω + ENNReal.ofReal (Real.exp (-θ * δ)) * B.indicator 1 ω := by
    filter_upwards [hpos] with ω hω
    by_cases h : δ < ξ 0 ω
    · rw [Set.indicator_of_mem (show ω ∈ B from h), Set.indicator_of_notMem
        (show ω ∉ Bᶜ from fun h' => h' h)]
      simp only [Pi.one_apply, mul_one, zero_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr; nlinarith
    · rw [Set.indicator_of_notMem (show ω ∉ B from h), Set.indicator_of_mem
        (show ω ∈ Bᶜ from h)]
      simp only [Pi.one_apply, mul_zero, add_zero]
      rw [ENNReal.ofReal_le_one]
      apply Real.exp_le_one_iff.mpr; nlinarith
  calc _ ≤ ∫⁻ ω, Bᶜ.indicator 1 ω + ENNReal.ofReal (Real.exp (-θ * δ)) * B.indicator 1 ω ∂μ :=
        lintegral_mono_ae hpt
    _ = μ Bᶜ + ENNReal.ofReal (Real.exp (-θ * δ)) * μ B := by
        rw [lintegral_add_left ((measurable_one).indicator hBm.compl),
          lintegral_const_mul _ ((measurable_one).indicator hBm),
          lintegral_indicator_one hBm.compl, lintegral_indicator_one hBm]
    _ = _ := by
        rw [prob_compl_eq_one_sub hBm, ← ofReal_measureReal (s := B), ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_sub _ hp0, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← ENNReal.ofReal_add (by linarith) (mul_nonneg (Real.exp_pos _).le hp0)]

lemma exists_delta (hpos : ∀ᵐ ω ∂μ, 0 < ξ 0 ω) (hm0 : Measurable (ξ 0)) :
    ∃ δ : ℝ, 0 < δ ∧ 0 < μ.real {ω | δ < ξ 0 ω} := by
  by_contra hcon
  push Not at hcon
  have hnull : ∀ k : ℕ, μ {ω | (1 / ((k : ℝ) + 1)) < ξ 0 ω} = 0 := by
    intro k
    have h1 := hcon (1 / ((k : ℝ) + 1)) (by positivity)
    have h2 : μ.real {ω | (1 / ((k : ℝ) + 1)) < ξ 0 ω} = 0 := le_antisymm h1 measureReal_nonneg
    rwa [measureReal_eq_zero_iff] at h2
  have hU : μ (⋃ k : ℕ, {ω | (1 / ((k : ℝ) + 1)) < ξ 0 ω}) = 0 := measure_iUnion_null hnull
  have hsub : {ω | 0 < ξ 0 ω} ⊆ ⋃ k : ℕ, {ω | (1 / ((k : ℝ) + 1)) < ξ 0 ω} := by
    intro ω hω
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0:ℝ) < ξ 0 ω from hω)
    exact Set.mem_iUnion.mpr ⟨k, hk⟩
  have h0 : μ {ω | 0 < ξ 0 ω} = 0 := measure_mono_null hsub hU
  have h1 : μ {ω | 0 < ξ 0 ω}ᶜ = 0 := by
    exact ae_iff.mp hpos
  have := measure_union_null h0 h1
  rw [Set.union_compl_self, measure_univ] at this
  exact one_ne_zero this

lemma one_sub_rho (p δ t : ℝ) (hp : 0 < p) (hδ : 0 < δ) (ht : 0 ≤ t) :
    p * δ / (1 + δ) / (t + 1) ≤ 1 - (1 - p + p * Real.exp (-(δ / (t + 1)))) := by
  set x := δ / (t + 1) with hx
  have ht1 : 0 < t + 1 := by linarith
  have hxt : x * (t + 1) = δ := by rw [hx]; field_simp
  have hx0 : 0 ≤ x := by positivity
  set E := Real.exp (-x) with hE
  have hE1 : (1 + x) * E ≤ 1 := by
    have h1 : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
    have h2 : Real.exp x * E = 1 := by rw [hE, ← Real.exp_add]; simp
    have hE0 : 0 < E := Real.exp_pos _
    nlinarith
  have hEle : E ≤ 1 := by rw [hE]; apply Real.exp_le_one_iff.mpr; linarith
  have h1 : x ≤ (1 - E) * (1 + x) := by nlinarith
  have h2 : δ ≤ (1 - E) * (1 + δ) * (t + 1) := by
    have h3 : x * (t + 1) ≤ (1 - E) * (1 + x) * (t + 1) := mul_le_mul_of_nonneg_right h1 ht1.le
    have h4 : 0 ≤ (1 - E) * (δ * t) := mul_nonneg (by linarith) (mul_nonneg hδ.le ht)
    nlinarith
  rw [div_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h2 hp.le]

lemma tail_bound (hmeas : ∀ n, Measurable (ξ n)) (hind : iIndepFun ξ μ)
    (hid : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ) (hpos : ∀ᵐ ω ∂μ, 0 < ξ 0 ω)
    (δ : ℝ) (hδ : 0 < δ) (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    μ {ω | ∑ i ∈ Finset.range n, ξ i ω ≤ t} ≤
      ENNReal.ofReal (Real.exp 1 * (1 - μ.real {ω | δ < ξ 0 ω} +
        μ.real {ω | δ < ξ 0 ω} * Real.exp (-(δ / (t + 1)))) ^ n) := by
  set p := μ.real {ω | δ < ξ 0 ω}
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := measureReal_le_one
  have ht1 : 0 < t + 1 := by linarith
  have hθ : (0:ℝ) ≤ 1 / (t + 1) := by positivity
  have hc := chernoff hmeas hind hid (1 / (t + 1)) t hθ n
  have hm := mgf_bound hpos (hmeas 0) (1 / (t + 1)) δ hθ
  have hρ0 : 0 ≤ 1 - p + p * Real.exp (-(δ / (t + 1))) := by
    have := Real.exp_pos (-(δ / (t + 1))); nlinarith
  have harg : -(1 / (t + 1)) * δ = -(δ / (t + 1)) := by ring
  rw [harg, mul_comm (Real.exp _) p] at hm
  refine hc.trans ?_
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_pow hρ0]
  gcongr
  rw [div_mul_eq_mul_div, one_mul, div_le_one ht1]; linarith

lemma sum_weighted (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    Summable (fun n : ℕ => (2 * (n:ℝ) + 1) * ρ ^ n) ∧
      ∑' n : ℕ, (2 * (n:ℝ) + 1) * ρ ^ n ≤ 2 / (1 - ρ) ^ 2 := by
  have hn : ‖ρ‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have hs1 : Summable (fun n : ℕ => (n:ℝ) * ρ ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have hs2 : Summable (fun n : ℕ => ρ ^ n) := summable_geometric_of_lt_one h0 h1
  have heq : (fun n : ℕ => (2 * (n:ℝ) + 1) * ρ ^ n) =
      fun n : ℕ => 2 * ((n:ℝ) * ρ ^ n) + ρ ^ n := by ext n; ring
  have hs : Summable (fun n : ℕ => (2 * (n:ℝ) + 1) * ρ ^ n) := by
    rw [heq]; exact (hs1.mul_left 2).add hs2
  refine ⟨hs, ?_⟩
  rw [heq, (hs1.mul_left 2).tsum_add hs2, tsum_mul_left, tsum_coe_mul_geometric_of_norm_lt_one hn,
    tsum_geometric_of_lt_one h0 h1]
  have hu : 0 < 1 - ρ := by linarith
  have hi : (1 - ρ)⁻¹ = (1 - ρ) / (1 - ρ) ^ 2 := by field_simp
  rw [hi, mul_div_assoc', ← add_div, div_le_div_iff_of_pos_right (by positivity)]
  linarith

lemma sq_tsum_le (a : ℕ → ℝ≥0∞) (ha : ∀ n, a n ≤ 1) :
    (∑' n, a n) ^ 2 ≤ ∑' n : ℕ, (2 * (n : ℝ≥0∞) + 1) * a n := by
  have hexp : (∑' n, a n) ^ 2 = ∑' n, ∑' m, a n * a m := by
    rw [sq, ← ENNReal.tsum_mul_right]; congr 1; ext n; rw [← ENNReal.tsum_mul_left]
  have hpt : ∀ n m, a n * a m ≤ (if m ≤ n then a n else 0) + (if n < m then a m else 0) := by
    intro n m
    by_cases h : m ≤ n
    · rw [if_pos h, if_neg (by omega), add_zero]
      calc a n * a m ≤ a n * 1 := mul_le_mul_right (ha m) _
        _ = a n := mul_one _
    · rw [if_neg h, if_pos (by omega), zero_add]
      calc a n * a m ≤ 1 * a m := mul_le_mul_left (ha n) _
        _ = a m := one_mul _
  have hA : ∀ n, ∑' m, (if m ≤ n then a n else 0) = ((n : ℝ≥0∞) + 1) * a n := by
    intro n
    rw [tsum_eq_sum (s := Finset.range (n + 1)) (fun m hm => by
      rw [Finset.mem_range] at hm; rw [if_neg (by omega)])]
    rw [Finset.sum_congr rfl (fun m hm => if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))),
      Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    push_cast; ring
  have hB : ∀ m, ∑' n, (if n < m then a m else 0) = (m : ℝ≥0∞) * a m := by
    intro m
    rw [tsum_eq_sum (s := Finset.range m) (fun n hn => by
      rw [Finset.mem_range] at hn; rw [if_neg hn])]
    rw [Finset.sum_congr rfl (fun n hn => if_pos (Finset.mem_range.mp hn)), Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  rw [hexp]
  calc ∑' n, ∑' m, a n * a m
      ≤ ∑' n, ∑' m, ((if m ≤ n then a n else 0) + (if n < m then a m else 0)) :=
        ENNReal.tsum_le_tsum (fun n => ENNReal.tsum_le_tsum (fun m => hpt n m))
    _ = ∑' n, ∑' m, (if m ≤ n then a n else 0) + ∑' n, ∑' m, (if n < m then a m else 0) := by
        simp_rw [ENNReal.tsum_add]
    _ = ∑' n : ℕ, ((n : ℝ≥0∞) + 1) * a n + ∑' m : ℕ, (m : ℝ≥0∞) * a m := by
        rw [ENNReal.tsum_comm (f := fun n m => if n < m then a m else 0)]
        simp_rw [hA, hB]
    _ = _ := by
        rw [← ENNReal.tsum_add]; congr 1; ext n; ring

lemma lint_ite (hmeas : ∀ n, Measurable (ξ n)) (n : ℕ) (t : ℝ) :
    ∫⁻ ω, (if ∑ i ∈ Finset.range n, ξ i ω ≤ t then (1:ℝ≥0∞) else 0) ∂μ =
      μ {ω | ∑ i ∈ Finset.range n, ξ i ω ≤ t} := by
  have hS : MeasurableSet {ω | ∑ i ∈ Finset.range n, ξ i ω ≤ t} :=
    measurableSet_le (Finset.measurable_sum _ (fun i _ => hmeas i)) measurable_const
  rw [← lintegral_indicator_one hS]
  congr 1

lemma meas_ite (hmeas : ∀ n, Measurable (ξ n)) (n : ℕ) (t : ℝ) :
    Measurable (fun ω => if ∑ i ∈ Finset.range n, ξ i ω ≤ t then (1:ℝ≥0∞) else 0) :=
  Measurable.ite (measurableSet_le (Finset.measurable_sum _ (fun i _ => hmeas i)) measurable_const)
    measurable_const measurable_const

lemma tail_uniform (hmeas : ∀ n, Measurable (ξ n)) (hind : iIndepFun ξ μ)
    (hid : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ) (hpos : ∀ᵐ ω ∂μ, 0 < ξ 0 ω) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t : ℝ, 0 ≤ t → ∃ ρ : ℝ, 0 ≤ ρ ∧ κ / (t + 1) ≤ 1 - ρ ∧
      ∀ n, μ {ω | ∑ i ∈ Finset.range n, ξ i ω ≤ t} ≤ ENNReal.ofReal (Real.exp 1 * ρ ^ n) := by
  obtain ⟨δ, hδ, hp⟩ := exists_delta hpos (hmeas 0)
  refine ⟨μ.real {ω | δ < ξ 0 ω} * δ / (1 + δ), by positivity, fun t ht => ?_⟩
  have hp1 : μ.real {ω | δ < ξ 0 ω} ≤ 1 := measureReal_le_one
  refine ⟨_, ?_, one_sub_rho _ δ t hp hδ ht, tail_bound hmeas hind hid hpos δ hδ t ht⟩
  have := Real.exp_pos (-(δ / (t + 1))); nlinarith

lemma count_sq (hmeas : ∀ n, Measurable (ξ n)) (κ ρ t : ℝ) (hκ : 0 < κ) (ht : 0 ≤ t)
    (hρ0 : 0 ≤ ρ) (hρ : κ / (t + 1) ≤ 1 - ρ)
    (htail : ∀ n, μ {ω | ∑ i ∈ Finset.range n, ξ i ω ≤ t} ≤ ENNReal.ofReal (Real.exp 1 * ρ ^ n)) :
    ∫⁻ ω, (∑' n : ℕ, if ∑ i ∈ Finset.range (n + 1), ξ i ω ≤ t then (1:ℝ≥0∞) else 0) ^ 2 ∂μ ≤
      ENNReal.ofReal (2 * Real.exp 1 / κ ^ 2 * (t + 1) ^ 2) := by
  have ht1 : 0 < t + 1 := by linarith
  have hu : 0 < 1 - ρ := lt_of_lt_of_le (by positivity) hρ
  have hρ1 : ρ < 1 := by linarith
  obtain ⟨hsum, hle⟩ := sum_weighted ρ hρ0 hρ1
  calc _ ≤ ∫⁻ ω, ∑' n : ℕ, (2 * (n : ℝ≥0∞) + 1) *
          (if ∑ i ∈ Finset.range (n + 1), ξ i ω ≤ t then (1:ℝ≥0∞) else 0) ∂μ := by
        apply lintegral_mono; intro ω
        apply sq_tsum_le; intro n; split_ifs <;> simp
    _ = ∑' n : ℕ, (2 * (n : ℝ≥0∞) + 1) * μ {ω | ∑ i ∈ Finset.range (n + 1), ξ i ω ≤ t} := by
        rw [lintegral_tsum (fun n => ((meas_ite hmeas (n+1) t).const_mul _).aemeasurable)]
        congr 1; ext n
        rw [lintegral_const_mul _ (meas_ite hmeas (n+1) t), lint_ite hmeas]
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (Real.exp 1 * ((2 * (n:ℝ) + 1) * ρ ^ n)) := by
        apply ENNReal.tsum_le_tsum; intro n
        have h2 : (2 * (n : ℝ≥0∞) + 1) = ENNReal.ofReal (2 * (n:ℝ) + 1) := by
          rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_mul zero_le_two]
          simp
        rw [h2]
        calc ENNReal.ofReal (2 * (n:ℝ) + 1) * μ {ω | ∑ i ∈ Finset.range (n + 1), ξ i ω ≤ t}
            ≤ ENNReal.ofReal (2 * (n:ℝ) + 1) * ENNReal.ofReal (Real.exp 1 * ρ ^ (n + 1)) :=
              mul_le_mul_right (htail (n + 1)) _
          _ ≤ ENNReal.ofReal (2 * (n:ℝ) + 1) * ENNReal.ofReal (Real.exp 1 * ρ ^ n) := by
              exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
                (pow_le_pow_of_le_one hρ0 hρ1.le (Nat.le_succ n)) (Real.exp_pos _).le)) _
          _ = _ := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    _ = ENNReal.ofReal (Real.exp 1 * ∑' n : ℕ, (2 * (n:ℝ) + 1) * ρ ^ n) := by
        rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
          (hsum.mul_left _)]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have h3 : 2 / (1 - ρ) ^ 2 ≤ 2 / κ ^ 2 * (t + 1) ^ 2 := by
          have h4 : (κ / (t + 1)) ^ 2 ≤ (1 - ρ) ^ 2 := pow_le_pow_left₀ (by positivity) hρ 2
          rw [div_pow] at h4
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          rw [div_le_iff₀ (by positivity)] at h4
          nlinarith
        calc Real.exp 1 * ∑' n : ℕ, (2 * (n:ℝ) + 1) * ρ ^ n ≤ Real.exp 1 * (2 / (1 - ρ) ^ 2) :=
              mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
          _ ≤ Real.exp 1 * (2 / κ ^ 2 * (t + 1) ^ 2) :=
              mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
          _ = _ := by ring

lemma sum_meas (κ ρ t : ℝ) (hκ : 0 < κ) (ht : 0 ≤ t)
    (hρ0 : 0 ≤ ρ) (hρ : κ / (t + 1) ≤ 1 - ρ)
    (htail : ∀ n, μ {ω | ∑ i ∈ Finset.range n, ξ i ω ≤ t} ≤ ENNReal.ofReal (Real.exp 1 * ρ ^ n)) :
    ∑' n, μ {ω | ∑ i ∈ Finset.range n, ξ i ω ≤ t} ≤
      ENNReal.ofReal (Real.exp 1 / κ * (t + 1)) := by
  have ht1 : 0 < t + 1 := by linarith
  have hu : 0 < 1 - ρ := lt_of_lt_of_le (by positivity) hρ
  have hρ1 : ρ < 1 := by linarith
  calc _ ≤ ∑' n : ℕ, ENNReal.ofReal (Real.exp 1 * ρ ^ n) := ENNReal.tsum_le_tsum htail
    _ = ENNReal.ofReal (Real.exp 1 * ∑' n : ℕ, ρ ^ n) := by
        rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
          ((summable_geometric_of_lt_one hρ0 hρ1).mul_left _)]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [tsum_geometric_of_lt_one hρ0 hρ1]
        have h3 : (1 - ρ)⁻¹ ≤ (t + 1) / κ := by
          rw [inv_eq_one_div, div_le_div_iff₀ hu hκ]
          rw [div_le_iff₀ ht1] at hρ; linarith
        calc Real.exp 1 * (1 - ρ)⁻¹ ≤ Real.exp 1 * ((t + 1) / κ) :=
              mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
          _ = _ := by ring

lemma max_pt (L t : ℝ) (hL : 0 ≤ L) (x : ℕ → ℝ) :
    (⨆ n : ℕ, if ∑ i ∈ Finset.range n, x i ≤ t then ENNReal.ofReal (x n) else 0) ≤
      ENNReal.ofReal L + ∑' n : ℕ, (if ∑ i ∈ Finset.range n, x i ≤ t then (1:ℝ≥0∞) else 0) *
        (if L < x n then ENNReal.ofReal (x n) else 0) := by
  apply iSup_le; intro n
  by_cases h1 : ∑ i ∈ Finset.range n, x i ≤ t
  · rw [if_pos h1]
    by_cases h2 : L < x n
    · calc ENNReal.ofReal (x n) ≤ ENNReal.ofReal L + ENNReal.ofReal (x n) := le_add_self
        _ ≤ _ := by
          gcongr
          have := ENNReal.le_tsum (f := fun n : ℕ => (if ∑ i ∈ Finset.range n, x i ≤ t then
            (1:ℝ≥0∞) else 0) * (if L < x n then ENNReal.ofReal (x n) else 0)) n
          simpa [h1, h2] using this
    · calc ENNReal.ofReal (x n) ≤ ENNReal.ofReal L := ENNReal.ofReal_le_ofReal (not_lt.mp h2)
        _ ≤ _ := le_self_add
  · rw [if_neg h1]; exact zero_le

lemma max_bound (hmeas : ∀ n, Measurable (ξ n)) (hind : iIndepFun ξ μ)
    (hid : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ) (L t : ℝ) (hL : 0 ≤ L) :
    ∫⁻ ω, (⨆ n : ℕ, if ∑ i ∈ Finset.range n, ξ i ω ≤ t then ENNReal.ofReal (ξ n ω) else 0) ∂μ ≤
      ENNReal.ofReal L + (∑' n, μ {ω | ∑ i ∈ Finset.range n, ξ i ω ≤ t}) *
        ∫⁻ ω, (if L < ξ 0 ω then ENNReal.ofReal (ξ 0 ω) else 0) ∂μ := by
  set g : ℝ → ℝ≥0∞ := fun x => if L < x then ENNReal.ofReal x else 0 with hg
  have hgm : Measurable g :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id) ENNReal.measurable_ofReal
      measurable_const
  set φ : ℝ → ℝ≥0∞ := fun x => if x ≤ t then (1:ℝ≥0∞) else 0 with hφ
  have hφm : Measurable φ :=
    Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
      measurable_const
  have hterm : ∀ n, ∫⁻ ω, (if ∑ i ∈ Finset.range n, ξ i ω ≤ t then (1:ℝ≥0∞) else 0) *
      g (ξ n ω) ∂μ = μ {ω | ∑ i ∈ Finset.range n, ξ i ω ≤ t} * ∫⁻ ω, g (ξ 0 ω) ∂μ := by
    intro n
    have hI : IndepFun (∑ j ∈ Finset.range n, ξ j) (ξ n) μ :=
      hind.indepFun_finsetSum_of_notMem hmeas (by simp)
    have hI2 := hI.comp hφm hgm
    have hfun : (fun ω => (if ∑ i ∈ Finset.range n, ξ i ω ≤ t then (1:ℝ≥0∞) else 0) *
        g (ξ n ω)) = fun ω => (φ ∘ (∑ j ∈ Finset.range n, ξ j)) ω * (g ∘ ξ n) ω := by
      ext ω; simp [hφ, Function.comp, Finset.sum_apply]
    have hSm : Measurable (∑ j ∈ Finset.range n, ξ j) := by
      have := Finset.measurable_sum (Finset.range n) (fun i _ => hmeas i)
      convert this using 1; ext ω; simp [Finset.sum_apply]
    rw [hfun, lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
      (hφm.comp hSm).aemeasurable
      (hgm.comp (hmeas n)).aemeasurable hI2]
    congr 1
    · rw [← lint_ite hmeas n t]; congr 1; ext ω; simp [hφ, Function.comp, Finset.sum_apply]
    · exact ((hid n).comp hgm).lintegral_eq
  calc _ ≤ ∫⁻ ω, (ENNReal.ofReal L + ∑' n : ℕ,
          (if ∑ i ∈ Finset.range n, ξ i ω ≤ t then (1:ℝ≥0∞) else 0) * g (ξ n ω)) ∂μ :=
        lintegral_mono (fun ω => max_pt L t hL (fun i => ξ i ω))
    _ = ENNReal.ofReal L + ∑' n : ℕ, ∫⁻ ω,
          (if ∑ i ∈ Finset.range n, ξ i ω ≤ t then (1:ℝ≥0∞) else 0) * g (ξ n ω) ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_tsum (f := fun n ω =>
          (if ∑ i ∈ Finset.range n, ξ i ω ≤ t then (1:ℝ≥0∞) else 0) * g (ξ n ω)) (fun n =>
          ((meas_ite hmeas n t).mul (hgm.comp (hmeas n))).aemeasurable)]
        simp
    _ = _ := by
        simp_rw [hterm]; rw [ENNReal.tsum_mul_right]

lemma eta_tendsto (hm0 : Measurable (ξ 0)) (hint : Integrable (ξ 0) μ) :
    Tendsto (fun L : ℕ => ∫⁻ ω, (if (L:ℝ) < ξ 0 ω then ENNReal.ofReal (ξ 0 ω) else 0) ∂μ)
      atTop (nhds 0) := by
  have h := tendsto_lintegral_of_dominated_convergence (μ := μ)
    (F := fun L : ℕ => fun ω => if (L:ℝ) < ξ 0 ω then ENNReal.ofReal (ξ 0 ω) else 0)
    (f := fun _ => 0) (fun ω => ENNReal.ofReal (ξ 0 ω))
    (fun L => Measurable.ite (measurableSet_lt measurable_const hm0)
      (ENNReal.measurable_ofReal.comp hm0) measurable_const)
    (fun L => Filter.Eventually.of_forall (fun ω => by
      dsimp only; split_ifs <;> simp))
    (hint.lintegral_lt_top).ne
    (Filter.Eventually.of_forall (fun ω => by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ⌈ξ 0 ω⌉₊] with L hL
      have : ξ 0 ω ≤ (L:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hL)
      simp [not_lt.mpr this]))
  simpa using h

lemma count_sq0 (hmeas : ∀ n, Measurable (ξ n)) (κ ρ t : ℝ) (hκ : 0 < κ) (ht : 0 ≤ t)
    (hρ0 : 0 ≤ ρ) (hρ : κ / (t + 1) ≤ 1 - ρ)
    (htail : ∀ n, μ {ω | ∑ i ∈ Finset.range n, ξ i ω ≤ t} ≤ ENNReal.ofReal (Real.exp 1 * ρ ^ n)) :
    ∫⁻ ω, (∑' n : ℕ, if ∑ i ∈ Finset.range n, ξ i ω ≤ t then (1:ℝ≥0∞) else 0) ^ 2 ∂μ ≤
      ENNReal.ofReal (2 * Real.exp 1 / κ ^ 2 * (t + 1) ^ 2) := by
  have ht1 : 0 < t + 1 := by linarith
  have hu : 0 < 1 - ρ := lt_of_lt_of_le (by positivity) hρ
  have hρ1 : ρ < 1 := by linarith
  obtain ⟨hsum, hle⟩ := sum_weighted ρ hρ0 hρ1
  calc _ ≤ ∫⁻ ω, ∑' n : ℕ, (2 * (n : ℝ≥0∞) + 1) *
          (if ∑ i ∈ Finset.range n, ξ i ω ≤ t then (1:ℝ≥0∞) else 0) ∂μ := by
        apply lintegral_mono; intro ω
        apply sq_tsum_le; intro n; split_ifs <;> simp
    _ = ∑' n : ℕ, (2 * (n : ℝ≥0∞) + 1) * μ {ω | ∑ i ∈ Finset.range n, ξ i ω ≤ t} := by
        rw [lintegral_tsum (fun n => ((meas_ite hmeas n t).const_mul _).aemeasurable)]
        congr 1; ext n
        rw [lintegral_const_mul _ (meas_ite hmeas n t), lint_ite hmeas]
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (Real.exp 1 * ((2 * (n:ℝ) + 1) * ρ ^ n)) := by
        apply ENNReal.tsum_le_tsum; intro n
        have h2 : (2 * (n : ℝ≥0∞) + 1) = ENNReal.ofReal (2 * (n:ℝ) + 1) := by
          rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_mul zero_le_two]
          simp
        rw [h2]
        calc ENNReal.ofReal (2 * (n:ℝ) + 1) * μ {ω | ∑ i ∈ Finset.range n, ξ i ω ≤ t}
            ≤ ENNReal.ofReal (2 * (n:ℝ) + 1) * ENNReal.ofReal (Real.exp 1 * ρ ^ n) :=
              mul_le_mul_right (htail n) _
          _ = _ := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    _ = ENNReal.ofReal (Real.exp 1 * ∑' n : ℕ, (2 * (n:ℝ) + 1) * ρ ^ n) := by
        rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
          (hsum.mul_left _)]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have h3 : 2 / (1 - ρ) ^ 2 ≤ 2 / κ ^ 2 * (t + 1) ^ 2 := by
          have h4 : (κ / (t + 1)) ^ 2 ≤ (1 - ρ) ^ 2 := pow_le_pow_left₀ (by positivity) hρ 2
          rw [div_pow] at h4
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          rw [div_le_iff₀ (by positivity)] at h4
          nlinarith
        calc Real.exp 1 * ∑' n : ℕ, (2 * (n:ℝ) + 1) * ρ ^ n ≤ Real.exp 1 * (2 / (1 - ρ) ^ 2) :=
              mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
          _ ≤ Real.exp 1 * (2 / κ ^ 2 * (t + 1) ^ 2) :=
              mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
          _ = _ := by ring

lemma pend_le_tsum (x : ℕ → ℝ) (hx : ∀ n, 0 ≤ x n) (t : ℝ) :
    (⨆ n : ℕ, ⨆ (_ : ∑ i ∈ Finset.range n, x i ≤ t), ((n + 1 : ℕ) : ℝ≥0∞)) ≤
      ∑' n : ℕ, if ∑ i ∈ Finset.range n, x i ≤ t then (1:ℝ≥0∞) else 0 := by
  refine iSup_le fun n => iSup_le fun hn => ?_
  calc ((n + 1 : ℕ) : ℝ≥0∞) = ∑ m ∈ Finset.range (n + 1),
        (if ∑ i ∈ Finset.range m, x i ≤ t then (1:ℝ≥0∞) else 0) := by
        rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ≥0∞))]
        · simp
        intro m hm
        have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [if_pos]
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.mpr hmn) (fun i _ _ => hx i)) hn
    _ ≤ _ := ENNReal.sum_le_tsum _

end BQ3_L13

open BramsonQueueing.Fluid BQ3_L13

namespace BQ3_L13

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma renewalSum_le_iff (r : PositiveIID Ω μ) (n : ℕ) (ω : Ω) (t : ℝ≥0) :
    renewalSum r n ω ≤ t ↔ ∑ i ∈ Finset.range n, ((r.beta i ω : ℝ≥0) : ℝ) ≤ (t : ℝ) := by
  rw [← NNReal.coe_le_coe, renewalSum, NNReal.coe_sum]

lemma B1_eq (r : PositiveIID Ω μ) (t : ℝ≥0) (ω : Ω) :
    renewalB1 r t ω = (⨆ n : ℕ, ⨆ (_ : ∑ i ∈ Finset.range n, ((r.beta i ω : ℝ≥0) : ℝ) ≤ (t : ℝ)),
      ((n + 1 : ℕ) : ℝ≥0∞)) / t := by
  simp only [renewalB1, renewalSum_le_iff]

lemma B2_eq (r : PositiveIID Ω μ) (t : ℝ≥0) (ω : Ω) :
    renewalB2 r t ω = (⨆ n : ℕ, if ∑ i ∈ Finset.range n, ((r.beta i ω : ℝ≥0) : ℝ) ≤ (t : ℝ)
      then ENNReal.ofReal ((r.beta n ω : ℝ≥0) : ℝ) else 0) / t := by
  simp only [renewalB2, renewalSum_le_iff]
  congr 1; congr 1; ext n
  split_ifs with h
  · simp [h]
  · simp [h]

end BQ3_L13

namespace BQ3_L13

lemma max_small (x : ℕ → ℝ) (hx : ∀ n, 0 ≤ x n) (m : ℝ) (hm : 0 < m)
    (h : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, x i) / n) atTop (𝓝 m))
    (η : ℝ) (hη : 0 < η) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ t ≥ T₀, ∀ n, ∑ i ∈ Finset.range n, x i ≤ t → x n ≤ η * t := by
  set δ := min (η / 8) (1 / 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have hδ2 : δ ≤ η / 8 := min_le_left _ _
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h (δ * m) (by positivity)
  set C := ∑ i ∈ Finset.range (N + 1), x i with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg (fun i _ => hx i)
  refine ⟨2 * (2 * m + C) / η + 1, by positivity, fun t ht n hn => ?_⟩
  have hηt : 2 * (2 * m + C) ≤ η * t := by
    have : 2 * (2 * m + C) / η ≤ t := by linarith
    rw [div_le_iff₀ hη] at this; linarith
  by_cases hnN : n ≤ N
  · have : x n ≤ C := Finset.single_le_sum (f := x) (fun i _ => hx i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hnN))
    nlinarith
  · push Not at hnN
    have hn1 : (0:ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hnN)
    have h1 := hN n hnN.le
    have h2 := hN (n + 1) (by omega)
    rw [Real.dist_eq, abs_lt] at h1 h2
    have hS1 : (m - δ * m) * n < ∑ i ∈ Finset.range n, x i := by
      have := h1.1; rw [lt_sub_iff_add_lt, ← lt_div_iff₀ hn1] at *; linarith
    have hn2 : (0:ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hS2 : ∑ i ∈ Finset.range (n + 1), x i < (m + δ * m) * ((n + 1 : ℕ) : ℝ) := by
      have := h2.2; rw [sub_lt_iff_lt_add, div_lt_iff₀ hn2] at this; linarith
    rw [Finset.sum_range_succ] at hS2
    push_cast at hS2

    have hxn : x n < 2 * δ * m * n + (1 + δ) * m := by nlinarith
    have hmn : (1 - δ) * m * n ≤ t := by nlinarith
    have hA : 2 * δ * m * n ≤ η / 2 * t := by
      have h4 : 2 * δ * m * n ≤ 4 * δ * ((1 - δ) * m * n) := by
        have : 0 ≤ δ * m * n := by positivity
        nlinarith
      have h5 : 4 * δ * ((1 - δ) * m * n) ≤ 4 * δ * t := by
        apply mul_le_mul_of_nonneg_left hmn; positivity
      have h6 : 4 * δ * t ≤ η / 2 * t := by
        apply mul_le_mul_of_nonneg_right (by linarith)
        have : 0 ≤ (1 - δ) * m * n := by
          have : 0 ≤ 1 - δ := by linarith
          positivity
        linarith
      linarith
    have hB : (1 + δ) * m ≤ η / 2 * t := by nlinarith
    linarith

lemma ennreal_of_real_bound (f : ℝ≥0 → ℝ≥0∞)
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ t in atTop, f t ≤ ENNReal.ofReal η) :
    Tendsto f atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hε' : ε = ⊤
  · exact Filter.Eventually.of_forall (fun _ => hε' ▸ le_top)
  · have hpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε'
    filter_upwards [h _ hpos] with t ht
    rwa [ENNReal.ofReal_toReal hε'] at ht

lemma ofReal_mul_inv (η : ℝ) (t : ℝ≥0) (ht : t ≠ 0) :
    ENNReal.ofReal (η * t) * (t : ℝ≥0∞)⁻¹ = ENNReal.ofReal η := by
  have hη : ENNReal.ofReal (η * t) = ENNReal.ofReal η * (t : ℝ≥0∞) := by
    by_cases h : 0 ≤ η
    · rw [ENNReal.ofReal_mul h, ENNReal.ofReal_coe_nnreal]
    · push Not at h
      rw [ENNReal.ofReal_of_nonpos (by nlinarith [t.2]), ENNReal.ofReal_of_nonpos h.le, zero_mul]
  rw [hη, mul_assoc, ENNReal.mul_inv_cancel (by simpa using ht) ENNReal.coe_ne_top, mul_one]

end BQ3_L13

open BQ3_L13

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (r : PositiveIID Ω μ) :
    UniformTail μ (fun t : {t : ℝ≥0 // 1 ≤ t} => renewalB1 r t.1) ∧
    (∀ ω, RenewalGood r ω → Tendsto (fun t : ℝ≥0 => renewalB2 r t ω) atTop (𝓝 0)) ∧
    Tendsto (fun t : ℝ≥0 => ∫⁻ ω, renewalB2 r t ω ∂μ) atTop (𝓝 0) := by
  set ξ : ℕ → Ω → ℝ := fun n ω => ((r.beta n ω : ℝ≥0) : ℝ) with hξ
  have hmeas : ∀ n, Measurable (ξ n) := fun n => measurable_coe_nnreal_real.comp (r.measurable n)
  have hind : iIndepFun ξ μ :=
    r.independent.comp (fun _ x => (x : ℝ)) (fun _ => measurable_coe_nnreal_real)
  have hid : ∀ n, IdentDistrib (ξ n) (ξ 0) μ μ :=
    fun n => (r.identically_distributed n).comp measurable_coe_nnreal_real
  have hpos : ∀ᵐ ω ∂μ, 0 < ξ 0 ω := by
    filter_upwards [r.positive 0] with ω h; exact_mod_cast h
  have hint : Integrable (ξ 0) μ := r.finite_mean
  obtain ⟨κ, hκ, hunif⟩ := tail_uniform hmeas hind hid hpos
  have hSm : ∀ n, Measurable (fun ω => ∑ i ∈ Finset.range n, ξ i ω) :=
    fun n => Finset.measurable_sum _ (fun i _ => hmeas i)
  refine ⟨?_, ?_, ?_⟩
  · 
    set C0 : ℝ := 2 * Real.exp 1 / κ ^ 2 with hC0
    have hC0p : 0 < C0 := by positivity
    intro ε hε
    refine ⟨⟨max 1 (4 * C0 / ε), by positivity⟩, fun M hM t => ?_⟩
    have hM1 : (1 : ℝ) ≤ M := le_trans (le_max_left _ _) (by exact_mod_cast hM)
    have hM2 : 4 * C0 / ε ≤ (M : ℝ) := le_trans (le_max_right _ _) (by exact_mod_cast hM)
    have hM0 : (M : ℝ≥0∞) ≠ 0 := by
      have : (0:ℝ) < M := by linarith
      exact_mod_cast this.ne'
    obtain ⟨t, ht1⟩ := t
    have ht0 : (0:ℝ) < t := lt_of_lt_of_le one_pos (by exact_mod_cast ht1)
    have htR : (1:ℝ) ≤ t := by exact_mod_cast ht1
    set T : Ω → ℝ≥0∞ := fun ω => ∑' n : ℕ,
      if ∑ i ∈ Finset.range n, ξ i ω ≤ (t : ℝ) then (1:ℝ≥0∞) else 0 with hT
    have hB1le : ∀ ω, renewalB1 r t ω ≤ T ω * (t : ℝ≥0∞)⁻¹ := by
      intro ω
      rw [B1_eq, div_eq_mul_inv]
      gcongr
      exact pend_le_tsum (fun i => ξ i ω) (fun i => NNReal.coe_nonneg _) t
    have hB1m : Measurable (fun ω => renewalB1 r t ω) := by
      have : (fun ω => renewalB1 r t ω) = fun ω =>
          (⨆ n : ℕ, if ∑ i ∈ Finset.range n, ξ i ω ≤ (t : ℝ)
            then ((n + 1 : ℕ) : ℝ≥0∞) else 0) / t := by
        funext ω; rw [B1_eq]; congr 1; congr 1; funext n
        rw [iSup_eq_if]; rfl
      rw [this]
      refine Measurable.div_const (Measurable.iSup (fun n => Measurable.ite
        (measurableSet_le (hSm n) measurable_const) measurable_const measurable_const)) _
    obtain ⟨ρ, hρ0, hρ, htail⟩ := hunif t ht0.le
    have hsq := count_sq0 hmeas κ ρ t hκ ht0.le hρ0 hρ htail
    have htinv : (t : ℝ≥0∞)⁻¹ ≠ ⊤ := by
      simp only [ne_eq, ENNReal.inv_eq_top, ENNReal.coe_eq_zero]
      exact_mod_cast ht0.ne'
    calc (∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ renewalB1 r t ω}, renewalB1 r t ω ∂μ)
        ≤ ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ renewalB1 r t ω},
            renewalB1 r t ω * renewalB1 r t ω * (M : ℝ≥0∞)⁻¹ ∂μ := by
          refine setLIntegral_mono' (measurableSet_le measurable_const hB1m) (fun ω hω => ?_)
          rw [mul_assoc]
          calc renewalB1 r t ω = renewalB1 r t ω * 1 := (mul_one _).symm
            _ ≤ _ := by
              gcongr
              rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hM0)
                (Or.inl ENNReal.coe_ne_top), one_mul]
              exact hω
      _ ≤ ∫⁻ ω, renewalB1 r t ω * renewalB1 r t ω * (M : ℝ≥0∞)⁻¹ ∂μ :=
          setLIntegral_le_lintegral _ _
      _ = (∫⁻ ω, renewalB1 r t ω * renewalB1 r t ω ∂μ) * (M : ℝ≥0∞)⁻¹ :=
          lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hM0)
      _ ≤ ((∫⁻ ω, T ω ^ 2 ∂μ) * ((t : ℝ≥0∞)⁻¹) ^ 2) * (M : ℝ≥0∞)⁻¹ := by
          gcongr
          rw [← lintegral_mul_const' _ _ (by simpa using htinv)]
          apply lintegral_mono; intro ω
          calc renewalB1 r t ω * renewalB1 r t ω
              ≤ (T ω * (t : ℝ≥0∞)⁻¹) * (T ω * (t : ℝ≥0∞)⁻¹) := by
                gcongr <;> exact hB1le ω
            _ = _ := by ring
      _ ≤ (ENNReal.ofReal (C0 * (t + 1) ^ 2) * ((t : ℝ≥0∞)⁻¹) ^ 2) * (M : ℝ≥0∞)⁻¹ := by
          gcongr
      _ ≤ ENNReal.ofReal (4 * C0) * (M : ℝ≥0∞)⁻¹ := by
          gcongr
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_inv_of_pos ht0,
            ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
          have h5 : ((t:ℝ) + 1) ^ 2 ≤ 4 * (t:ℝ) ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_left h5 hC0p.le]
      _ ≤ ε := by
          rw [← div_eq_mul_inv]
          apply ENNReal.div_le_of_le_mul
          have h4 : 4 * C0 ≤ (ε : ℝ) * M := by
            rw [div_le_iff₀ (by exact_mod_cast hε)] at hM2; linarith
          calc ENNReal.ofReal (4 * C0) ≤ ENNReal.ofReal ((ε : ℝ) * M) :=
                ENNReal.ofReal_le_ofReal h4
            _ = (ε : ℝ≥0∞) * M := by
                rw [ENNReal.ofReal_mul (by positivity)]; simp
  · 
    intro ω hω
    have hm : 0 < renewalMean r := by
      unfold renewalMean
      rw [integral_pos_iff_support_of_nonneg_ae
        (Filter.Eventually.of_forall (fun ω => NNReal.coe_nonneg _)) r.finite_mean]
      have hsupp : ∀ᵐ ω ∂μ, ω ∈ Function.support (fun ω => ((r.beta 0 ω : ℝ≥0) : ℝ)) := by
        filter_upwards [hpos] with ω h; exact h.ne'
      have h0 : μ (Function.support (fun ω => ((r.beta 0 ω : ℝ≥0) : ℝ)))ᶜ = 0 :=
        ae_iff.mp hsupp
      have := measure_univ_le_add_compl (μ := μ)
        (Function.support (fun ω => ((r.beta 0 ω : ℝ≥0) : ℝ)))
      rw [h0, add_zero, measure_univ] at this
      exact lt_of_lt_of_le one_pos this
    have hS : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, ξ i ω) / n) atTop
        (𝓝 (renewalMean r)) := by
      have := hω
      unfold RenewalGood renewalSum at this
      simpa [hξ, NNReal.coe_sum] using this
    apply ennreal_of_real_bound
    intro η hη
    obtain ⟨T₀, hT₀, hT⟩ := max_small (fun i => ξ i ω) (fun i => NNReal.coe_nonneg _) _ hm hS η hη
    filter_upwards [eventually_ge_atTop T₀.toNNReal] with t ht
    have ht' : T₀ ≤ (t : ℝ) := by
      have := (Real.toNNReal_le_iff_le_coe).mp ht; exact this
    have htpos : t ≠ 0 := by
      intro h; rw [h] at ht'; simp at ht'; linarith
    rw [B2_eq, div_eq_mul_inv, ← ofReal_mul_inv η t htpos]
    gcongr
    refine iSup_le fun n => ?_
    split_ifs with h
    · exact ENNReal.ofReal_le_ofReal (hT t ht' n h)
    · exact zero_le
  · 
    have hmax0 : ∀ (L t : ℝ), 0 ≤ L → 0 ≤ t →
        ∫⁻ ω, (⨆ n : ℕ, if ∑ i ∈ Finset.range n, ξ i ω ≤ t then ENNReal.ofReal (ξ n ω) else 0)
          ∂μ ≤ ENNReal.ofReal L +
          ENNReal.ofReal (Real.exp 1 / κ * (t + 1)) *
            ∫⁻ ω, (if L < ξ 0 ω then ENNReal.ofReal (ξ 0 ω) else 0) ∂μ := by
      intro L t hL ht
      obtain ⟨ρ, hρ0, hρ, htail⟩ := hunif t ht
      refine (max_bound hmeas hind hid L t hL).trans ?_
      gcongr
      exact sum_meas κ ρ t hκ ht hρ0 hρ htail
    have hlin : ∀ δ : ℝ, 0 < δ → ∃ T₀ : ℝ, ∀ t : ℝ, T₀ ≤ t →
        ∫⁻ ω, (⨆ n : ℕ, if ∑ i ∈ Finset.range n, ξ i ω ≤ t then ENNReal.ofReal (ξ n ω) else 0)
          ∂μ ≤ ENNReal.ofReal (δ * t) := by
      intro δ hδ
      have hε : (0:ℝ≥0∞) < ENNReal.ofReal (δ * κ / (4 * Real.exp 1)) := by
        rw [ENNReal.ofReal_pos]; positivity
      obtain ⟨L, hL⟩ := ((ENNReal.tendsto_nhds_zero.mp (eta_tendsto (hmeas 0) hint)) _ hε).exists
      refine ⟨max 1 (2 * L / δ), fun t ht => ?_⟩
      have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
      have ht2 : 2 * L / δ ≤ t := (le_max_right _ _).trans ht
      refine (hmax0 L t (Nat.cast_nonneg L) (by linarith)).trans ?_
      calc ENNReal.ofReal L + ENNReal.ofReal (Real.exp 1 / κ * (t + 1)) *
            ∫⁻ ω, (if (L:ℝ) < ξ 0 ω then ENNReal.ofReal (ξ 0 ω) else 0) ∂μ
          ≤ ENNReal.ofReal L + ENNReal.ofReal (Real.exp 1 / κ * (t + 1)) *
            ENNReal.ofReal (δ * κ / (4 * Real.exp 1)) := by gcongr
        _ = ENNReal.ofReal (L + δ * (t + 1) / 4) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
              (by positivity)]
            congr 1; field_simp
        _ ≤ _ := by
            apply ENNReal.ofReal_le_ofReal
            rw [div_le_iff₀ hδ] at ht2
            nlinarith
    apply ennreal_of_real_bound
    intro η hη
    obtain ⟨T₀, hT₀⟩ := hlin η hη
    filter_upwards [eventually_ge_atTop (max T₀ 1).toNNReal] with t ht
    have ht' : max T₀ 1 ≤ (t : ℝ) := (Real.toNNReal_le_iff_le_coe).mp ht
    have htpos : t ≠ 0 := by
      intro h; rw [h] at ht'; simp at ht'; linarith [ht'.2]
    have hcoe : ∀ ω, renewalB2 r t ω = (⨆ n : ℕ, if ∑ i ∈ Finset.range n, ξ i ω ≤ (t : ℝ)
        then ENNReal.ofReal (ξ n ω) else 0) * (t : ℝ≥0∞)⁻¹ := by
      intro ω; rw [B2_eq, div_eq_mul_inv]
    simp_rw [hcoe]
    rw [lintegral_mul_const' _ _ (by simpa using htpos), ← ofReal_mul_inv η t htpos]
    gcongr
    exact hT₀ t (le_trans (le_max_left _ _) ht')
