-- Prove2me | solution 1 for ShortPathDequant.theorem_2_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:44:31.421099+00:00
-- url     : https://prove2.me/submissions/5095d045-cac9-4080-a396-ef609350929a

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

open ShortPathDequant
open Filter Topology

open Classical in
/-- Expected total cost of "repeat until the sample leaves `G`", for independent trials: the
`i`-th trial is paid iff all earlier trials stayed in `G`. -/
private lemma geom_sum_bound {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → β) (hY : ∀ i, Measurable (Y i)) (hind : iIndepFun Y P)
    (G : Set β) (hG : MeasurableSet G) (c : β → ℝ≥0∞) (hc : Measurable c) (q τ : ℝ≥0∞)
    (hq : ∀ i, P (Y i ⁻¹' G) ≤ q) (hτ : ∀ i, ∫⁻ ω, c (Y i ω) ∂P ≤ τ) :
    ∫⁻ ω, ∑' i, (if ∀ j < i, Y j ω ∈ G then c (Y i ω) else 0) ∂P ≤ τ * (1 - q)⁻¹ := by
  -- the `i`-th term as a product of independent factors
  have hterm : ∀ i : ℕ, ∀ ω,
      (if ∀ j < i, Y j ω ∈ G then c (Y i ω) else 0)
        = ∏ j ∈ range (i + 1), (if j < i then G.indicator 1 else c) (Y j ω) := by
    intro i ω
    rw [prod_range_succ, if_neg (lt_irrefl i)]
    have hprod : ∏ j ∈ range i, (if j < i then G.indicator 1 else c) (Y j ω)
        = ∏ j ∈ range i, (if Y j ω ∈ G then (1 : ℝ≥0∞) else 0) := by
      refine prod_congr rfl fun j hj => ?_
      rw [if_pos (mem_range.mp hj), Set.indicator_apply]
      rfl
    rw [hprod, prod_boole]
    by_cases h : ∀ j < i, Y j ω ∈ G
    · rw [if_pos h, if_pos (fun j hj => h j (mem_range.mp hj)), one_mul]
    · rw [if_neg h, if_neg (fun h' => h fun j hj => h' j (mem_range.mpr hj)), zero_mul]
  have hgm : ∀ i j : ℕ, Measurable (if j < i then G.indicator 1 else c) := by
    intro i j
    split_ifs
    · exact measurable_one.indicator hG
    · exact hc
  have hmeas : ∀ i, Measurable fun ω =>
      ∏ j ∈ range (i + 1), (if j < i then G.indicator 1 else c) (Y j ω) := by
    intro i
    exact Finset.measurable_prod _ fun j _ => (hgm i j).comp (hY j)
  have hbound : ∀ i : ℕ,
      ∫⁻ ω, (if ∀ j < i, Y j ω ∈ G then c (Y i ω) else 0) ∂P ≤ τ * q ^ i := by
    intro i
    simp_rw [hterm i]
    have hind' : iIndepFun (fun j ω => (if j < i then G.indicator 1 else c) (Y j ω)) P :=
      hind.comp (fun j => if j < i then G.indicator 1 else c) (hgm i)
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun (range (i + 1)) _ hind'
      (fun j => (hgm i j).comp (hY j)), prod_range_succ, if_neg (lt_irrefl i)]
    have hfac : ∀ j ∈ range i,
        ∫⁻ ω, (if j < i then G.indicator 1 else c) (Y j ω) ∂P = P (Y j ⁻¹' G) := by
      intro j hj
      rw [if_pos (mem_range.mp hj)]
      have : (fun ω => G.indicator (1 : β → ℝ≥0∞) (Y j ω)) = (Y j ⁻¹' G).indicator 1 := by
        funext ω
        simp [Set.indicator_apply]
      rw [this, lintegral_indicator_one ((hY j) hG)]
    rw [prod_congr rfl hfac, mul_comm]
    have hq' : ∏ j ∈ range i, P (Y j ⁻¹' G) ≤ q ^ i := by
      calc ∏ j ∈ range i, P (Y j ⁻¹' G) ≤ ∏ _j ∈ range i, q :=
            prod_le_prod' fun j _ => hq j
        _ = q ^ i := by rw [prod_const, card_range]
    exact mul_le_mul' (hτ i) hq'
  calc ∫⁻ ω, ∑' i, (if ∀ j < i, Y j ω ∈ G then c (Y i ω) else 0) ∂P
      = ∑' i, ∫⁻ ω, (if ∀ j < i, Y j ω ∈ G then c (Y i ω) else 0) ∂P := by
        rw [lintegral_tsum]
        intro i
        have : (fun ω => if ∀ j < i, Y j ω ∈ G then c (Y i ω) else 0)
            = fun ω => ∏ j ∈ range (i + 1), (if j < i then G.indicator 1 else c) (Y j ω) := by
          funext ω
          exact hterm i ω
        rw [this]
        exact (hmeas i).aemeasurable
    _ ≤ ∑' i, τ * q ^ i := ENNReal.tsum_le_tsum hbound
    _ = τ * (1 - q)⁻¹ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]


private lemma rs_bound {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (T : Finset α) (f : α → Bool) (region : α → Finset α) (searchCost : α → ℝ≥0∞)
    (τsearch : ℝ≥0∞) (hsearch : ∀ x ∈ T, searchCost x ≤ τsearch)
    (S : Finset α) (hST : S ⊆ T) (hS : S.Nonempty)
    (hreg : ∀ x ∈ S, ∃ y ∈ region x, f y = true) (p : ℝ≥0∞)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → α) (hZ : IsUniformSource P Z) :
    ∫⁻ ω, rsSteps T region f p searchCost (fun j => Z j ω) ∂P
      ≤ ((Fintype.card α : ℝ≥0∞) / S.card) * p + ((T.card : ℝ≥0∞) / S.card) * τsearch := by
  classical
  obtain ⟨hZm, hZind, hZlaw⟩ := hZ
  haveI : Nonempty α := ⟨hS.choose⟩
  set G : Set α := {x | ¬ rsAccepts T region f x} with hGdef
  have hall : ∀ s : Set α, MeasurableSet s := fun s => s.toFinite.measurableSet
  have hsc : Measurable searchCost := measurable_of_countable searchCost
  set c : α → ℝ≥0∞ := fun x => p + (if x ∈ T then searchCost x else 0) with hcdef
  have hc : Measurable c := measurable_of_countable c
  have hn0 : (Fintype.card α : ℝ≥0∞) ≠ 0 := by simp
  have hntop : (Fintype.card α : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hS0 : (S.card : ℝ≥0∞) ≠ 0 := by simpa using hS.ne_empty
  have hunif : ∀ s : Finset α,
      uniformOn (Set.univ : Set α) (↑s : Set α) = (s.card : ℝ≥0∞) / Fintype.card α := by
    intro s
    rw [uniformOn_univ, Measure.count_apply_finset]
  have hSle : (S.card : ℝ≥0∞) / Fintype.card α ≤ 1 := by
    rw [← hunif]
    exact prob_le_one
  -- probability that one raw sample does not end the algorithm
  have hq : ∀ i, P (Z i ⁻¹' G) ≤ 1 - (S.card : ℝ≥0∞) / Fintype.card α := by
    intro i
    rw [← Measure.map_apply (hZm i) (hall _), hZlaw i]
    have hsub : G ⊆ (↑S : Set α)ᶜ := by
      intro x hx hxS
      exact hx ⟨hST hxS, hreg x hxS⟩
    calc uniformOn (Set.univ : Set α) G ≤ uniformOn (Set.univ : Set α) (↑S : Set α)ᶜ :=
          measure_mono hsub
      _ = 1 - uniformOn (Set.univ : Set α) ↑S := prob_compl_eq_one_sub (hall _)
      _ = 1 - (S.card : ℝ≥0∞) / Fintype.card α := by rw [hunif]
  -- expected cost of one raw sample
  have hτ : ∀ i, ∫⁻ ω, c (Z i ω) ∂P
      ≤ p + τsearch * ((T.card : ℝ≥0∞) / Fintype.card α) := by
    intro i
    rw [← lintegral_map hc (hZm i), hZlaw i]
    have hsplit : c = fun x => p + (↑T : Set α).indicator searchCost x := by
      funext x
      simp only [hcdef, Set.indicator_apply, Finset.mem_coe]
    rw [hsplit, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_indicator (hall _)]
    gcongr
    calc ∫⁻ x in (↑T : Set α), searchCost x ∂uniformOn Set.univ
        ≤ ∫⁻ _x in (↑T : Set α), τsearch ∂uniformOn Set.univ :=
          setLIntegral_mono measurable_const fun x hx => hsearch x hx
      _ = τsearch * ((T.card : ℝ≥0∞) / Fintype.card α) := by
          rw [setLIntegral_const, hunif]
  have key := geom_sum_bound Z hZm hZind G (hall _) c hc _ _ hq hτ
  rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top hSle,
    ENNReal.inv_div (a := (S.card : ℝ≥0∞)) (b := (Fintype.card α : ℝ≥0∞)) (Or.inl hntop)
      (Or.inl hn0)] at key
  calc ∫⁻ ω, rsSteps T region f p searchCost (fun j => Z j ω) ∂P
      ≤ (p + τsearch * ((T.card : ℝ≥0∞) / Fintype.card α)) *
          ((Fintype.card α : ℝ≥0∞) / S.card) := by
        refine le_trans (le_of_eq ?_) key
        unfold rsSteps
        refine lintegral_congr fun ω => tsum_congr fun i => ?_
        simp only [hGdef, hcdef, Set.mem_setOf_eq]
    _ = ((Fintype.card α : ℝ≥0∞) / S.card) * p + ((T.card : ℝ≥0∞) / S.card) * τsearch := by
        simp only [div_eq_mul_inv]
        calc (p + τsearch * ((T.card : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹)) *
              ((Fintype.card α : ℝ≥0∞) * (S.card : ℝ≥0∞)⁻¹)
            = (Fintype.card α : ℝ≥0∞) * (S.card : ℝ≥0∞)⁻¹ * p
              + (T.card : ℝ≥0∞) * (S.card : ℝ≥0∞)⁻¹ * τsearch *
                ((Fintype.card α : ℝ≥0∞)⁻¹ * (Fintype.card α : ℝ≥0∞)) := by ring
          _ = _ := by rw [ENNReal.inv_mul_cancel hn0 hntop, mul_one]

/-- **Theorem 2.4** (Black-box exact optimization from threshold and successful-set bounds),
arXiv:2604.12131v1, p. 10 (PDF 12).

Fix the `o(n)` functions `g₁, g₂` of assumptions 6–7 and the polynomial cost `p(n)` of one raw
sample of `{−1, 1}^n` with its membership test in `T_η` (assumption 1). Then there is `f = o(n)`
such that for every `n`, every objective `H` on `{−1, 1}^n`, every `η ∈ (0, 1)` and all exponents
`γ_η, κ_η` (which may depend on the instance): if `S_η ⊆ T_η` (assumption 2), the regions
`N_η(x)` (assumption 3) contain an optimum for `x ∈ S_η` (assumption 4),
`|T_η| ≤ 2^{(1−γ_η)n}` (5), `|S_η| ≥ 2^{κ_η n − g₁(n)}` (6) and every `N_η(x)`, `x ∈ T_η`, is
searched in `2^{κ_η n + g₂(n)}` steps (7), then rejection-sampling conditioning-and-search finds an
optimum in expected time `2^{(1 − min{γ_η, κ_η})n + f(n)}`. -/
theorem solution (g₁ g₂ : ℕ → ℝ) (hg₁ : IsLittleON g₁) (hg₂ : IsLittleON g₂)
    (p : ℕ → NNReal) (hp : ∃ (A : NNReal) (d : ℕ), ∀ n, p n ≤ A * ((n : NNReal) + 1) ^ d) :
    ∃ f : ℕ → ℝ, IsLittleON f ∧
      ∀ (n : ℕ) (H : Cube n → ℝ) (η γ κ : ℝ), 0 < η → η < 1 →
      ∀ (S : Finset (Cube n)) (region : Cube n → Finset (Cube n))
        (searchCost : Cube n → ℝ≥0∞),
        S ⊆ thresholdSet H η →
        (∀ x ∈ S, ∃ y ∈ region x, H y = Hmin H) →
        ((thresholdSet H η).card : ℝ) ≤ 2 ^ ((1 - γ) * n) →
        (2 : ℝ) ^ (κ * n - g₁ n) ≤ S.card →
        (∀ x ∈ thresholdSet H η, searchCost x ≤ ENNReal.ofReal (2 ^ (κ * n + g₂ n))) →
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (Z : ℕ → Ω → Cube n), IsUniformSource P Z →
          ∫⁻ ω, rsSteps (thresholdSet H η) region (fun y => decide (H y = Hmin H))
              (p n : ℝ≥0∞) searchCost (fun j => Z j ω) ∂P
            ≤ ENNReal.ofReal (2 ^ ((1 - min γ κ) * n + f n)) := by
  classical
  obtain ⟨A, d, hpA⟩ := hp
  have h2pos : ∀ x : ℝ, (0 : ℝ) < (2 : ℝ) ^ x := fun x => Real.rpow_pos_of_pos two_pos x
  refine ⟨fun n => g₁ n + Real.logb 2 ((p n : ℝ) + 2 ^ g₂ n), ?_, ?_⟩
  · -- the correction term is `o(n)`
    unfold IsLittleON at hg₁ hg₂ ⊢
    have hsplit : (fun n : ℕ => (g₁ n + Real.logb 2 ((p n : ℝ) + 2 ^ g₂ n)) / (n : ℝ))
        = fun n : ℕ => g₁ n / n + Real.logb 2 ((p n : ℝ) + 2 ^ g₂ n) / n := by
      funext n
      rw [add_div]
    rw [hsplit]
    have hA1 : (1 : ℝ) ≤ (A : ℝ) + 1 := by linarith [A.2]
    have hlow : ∀ n : ℕ, g₂ n / n ≤ Real.logb 2 ((p n : ℝ) + 2 ^ g₂ n) / n := by
      intro n
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith [(p n).2, h2pos (g₂ n)])]
      linarith [(p n).2]
    have hupp : ∀ n : ℕ, Real.logb 2 ((p n : ℝ) + 2 ^ g₂ n) / n
        ≤ (Real.logb 2 ((A : ℝ) + 1) + d * Real.logb 2 ((n : ℝ) + 1) + 1 + |g₂ n|) / n := by
      intro n
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have hpow1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ d := one_le_pow₀ hn1
      have hB1 : (1 : ℝ) ≤ ((A : ℝ) + 1) * ((n : ℝ) + 1) ^ d := by nlinarith
      have hpn : (p n : ℝ) ≤ ((A : ℝ) + 1) * ((n : ℝ) + 1) ^ d := by
        have h := hpA n
        have h' : (p n : ℝ) ≤ (A : ℝ) * ((n : ℝ) + 1) ^ d := by exact_mod_cast h
        nlinarith
      have hg2 : (2 : ℝ) ^ g₂ n ≤ 2 ^ |g₂ n| :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (le_abs_self _)
      have hg2' : (1 : ℝ) ≤ 2 ^ |g₂ n| := Real.one_le_rpow one_le_two (abs_nonneg _)
      have hbound : (p n : ℝ) + 2 ^ g₂ n
          ≤ ((A : ℝ) + 1) * ((n : ℝ) + 1) ^ d * 2 * 2 ^ |g₂ n| := by
        nlinarith
      have hpos : 0 < (p n : ℝ) + 2 ^ g₂ n := by linarith [(p n).2, h2pos (g₂ n)]
      calc Real.logb 2 ((p n : ℝ) + 2 ^ g₂ n)
          ≤ Real.logb 2 (((A : ℝ) + 1) * ((n : ℝ) + 1) ^ d * 2 * 2 ^ |g₂ n|) :=
            Real.logb_le_logb_of_le one_lt_two hpos hbound
        _ = Real.logb 2 ((A : ℝ) + 1) + d * Real.logb 2 ((n : ℝ) + 1) + 1 + |g₂ n| := by
            have hApos : (0 : ℝ) < (A : ℝ) + 1 := by linarith
            have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
            rw [Real.logb_mul (by positivity) (by positivity),
              Real.logb_mul (by positivity) (by norm_num),
              Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
              Real.logb_self_eq_one one_lt_two, Real.logb_rpow two_pos (by norm_num)]
    have hlim : Tendsto (fun n : ℕ =>
        (Real.logb 2 ((A : ℝ) + 1) + d * Real.logb 2 ((n : ℝ) + 1) + 1 + |g₂ n|) / n)
        atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => (Real.logb 2 ((A : ℝ) + 1) + 1) / (n : ℝ)) atTop
          (nhds 0) := tendsto_const_div_atTop_nhds_zero_nat _
      have h2 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (nhds 0) := by
        have h := Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
        have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
          Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
        refine (h.comp hn).congr fun n => ?_
        simp only [Function.comp, pow_one]
        congr 1
        ring
      have h3 : Tendsto (fun n : ℕ => |g₂ n| / (n : ℝ)) atTop (nhds 0) := by
        have h := hg₂.abs
        simp only [abs_zero] at h
        refine h.congr fun n => ?_
        rw [abs_div, Nat.abs_cast]
      have h4 : Tendsto (fun n : ℕ => (d : ℝ) / Real.log 2 * (Real.log ((n : ℝ) + 1) / (n : ℝ)))
          atTop (nhds 0) := by
        simpa using h2.const_mul ((d : ℝ) / Real.log 2)
      have h5 := (h1.add h4).add h3
      simp only [add_zero] at h5
      refine h5.congr fun n => ?_
      simp only [Real.logb]
      ring
    have hlog := tendsto_of_tendsto_of_tendsto_of_le_of_le hg₂ hlim hlow hupp
    simpa using hg₁.add hlog
  · intro n H η γ κ hη0 hη1 S region searchCost hST hreg hT hS hsearch Ω _ P _ Z hZ
    have hSpos : (0 : ℝ) < S.card := lt_of_lt_of_le (h2pos _) hS
    have hSne : S.Nonempty := by
      rw [← Finset.card_pos]
      exact_mod_cast hSpos
    have key := rs_bound (thresholdSet H η) (fun y => decide (H y = Hmin H)) region searchCost
      (ENNReal.ofReal (2 ^ (κ * n + g₂ n))) hsearch S hST hSne
      (fun x hx => by
        obtain ⟨y, hy, hy'⟩ := hreg x hx
        exact ⟨y, hy, by simpa using hy'⟩) (p n) P Z hZ
    refine key.trans ?_
    set c := min γ κ with hc
    have hN : (Fintype.card (Cube n) : ℝ) = (2 : ℝ) ^ (n : ℝ) := by
      rw [Real.rpow_natCast]
      simp [Cube]
    set N : ℝ := (Fintype.card (Cube n) : ℝ) with hNdef
    set s : ℝ := (S.card : ℝ) with hsdef
    set t : ℝ := ((thresholdSet H η).card : ℝ) with htdef
    set pn : ℝ := (p n : ℝ) with hpndef
    have hpn0 : 0 ≤ pn := (p n).2
    have hN0 : 0 ≤ N := Nat.cast_nonneg _
    have ht0 : 0 ≤ t := Nat.cast_nonneg _
    -- the real inequality
    have hreal : N / s * pn + t / s * 2 ^ (κ * n + g₂ n)
        ≤ 2 ^ ((1 - c) * n + (g₁ n + Real.logb 2 (pn + 2 ^ g₂ n))) := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hcκ : c ≤ κ := min_le_right γ κ
      have hcγ : c ≤ γ := min_le_left γ κ
      have hNs : N / s ≤ 2 ^ ((1 - c) * n + g₁ n) := by
        calc N / s ≤ N / 2 ^ (κ * n - g₁ n) := div_le_div_of_nonneg_left hN0 (h2pos _) hS
          _ = 2 ^ ((n : ℝ) - (κ * n - g₁ n)) := by rw [hN, ← Real.rpow_sub two_pos]
          _ ≤ 2 ^ ((1 - c) * n + g₁ n) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
      have hTs : t / s * 2 ^ (κ * n + g₂ n) ≤ 2 ^ ((1 - c) * n + g₁ n) * 2 ^ g₂ n := by
        calc t / s * 2 ^ (κ * n + g₂ n)
            ≤ 2 ^ ((1 - γ) * n) / 2 ^ (κ * n - g₁ n) * 2 ^ (κ * n + g₂ n) :=
              mul_le_mul_of_nonneg_right (div_le_div₀ (h2pos _).le hT (h2pos _) hS)
                (h2pos _).le
          _ = 2 ^ ((1 - γ) * n - (κ * n - g₁ n) + (κ * n + g₂ n)) := by
              rw [← Real.rpow_sub two_pos, ← Real.rpow_add two_pos]
          _ ≤ 2 ^ ((1 - c) * n + g₁ n + g₂ n) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
          _ = 2 ^ ((1 - c) * n + g₁ n) * 2 ^ g₂ n := by rw [Real.rpow_add two_pos]
      have hpos : 0 < pn + 2 ^ g₂ n := by linarith [h2pos (g₂ n)]
      calc N / s * pn + t / s * 2 ^ (κ * n + g₂ n)
          ≤ 2 ^ ((1 - c) * n + g₁ n) * pn + 2 ^ ((1 - c) * n + g₁ n) * 2 ^ g₂ n :=
            add_le_add (mul_le_mul_of_nonneg_right hNs hpn0) hTs
        _ = 2 ^ ((1 - c) * n + g₁ n) * (pn + 2 ^ g₂ n) := by ring
        _ = 2 ^ ((1 - c) * n + (g₁ n + Real.logb 2 (pn + 2 ^ g₂ n))) := by
            rw [← add_assoc, Real.rpow_add two_pos ((1 - c) * n + g₁ n),
              Real.rpow_logb two_pos (by norm_num) hpos]
    -- back to `ℝ≥0∞`
    have hconv : ((Fintype.card (Cube n) : ℝ≥0∞) / S.card) * (p n : ℝ≥0∞)
        + (((thresholdSet H η).card : ℝ≥0∞) / S.card) * ENNReal.ofReal (2 ^ (κ * n + g₂ n))
        = ENNReal.ofReal (N / s * pn + t / s * 2 ^ (κ * n + g₂ n)) := by
      rw [ENNReal.ofReal_add (mul_nonneg (div_nonneg hN0 hSpos.le) hpn0)
          (mul_nonneg (div_nonneg ht0 hSpos.le) (h2pos _).le),
        ENNReal.ofReal_mul (div_nonneg hN0 hSpos.le),
        ENNReal.ofReal_mul (div_nonneg ht0 hSpos.le),
        ENNReal.ofReal_div_of_pos hSpos, ENNReal.ofReal_div_of_pos hSpos]
      simp [hNdef, hsdef, htdef, hpndef]
    rw [hconv]
    exact ENNReal.ofReal_le_ofReal hreal
