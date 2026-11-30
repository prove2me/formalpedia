-- Prove2me | solution 1 for FoundationsRL.LSVI.proposition_46
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:41:13.92212+00:00
-- url     : https://prove2.me/submissions/37236720-8d69-4aed-8a1d-0ce7eb099970

import Mathlib
import Definitions.hex_a8.hex_48.Def_FoundationsRL_LSVI_EpisodicMDP
import Definitions.hex_dd.hex_0b.Def_FoundationsRL_LSVI_IsLowRank
import Definitions.hex_1e.hex_f7.Def_FoundationsRL_LSVI_IsLSVITrace
import Definitions.hex_d4.hex_b5.Def_FoundationsRL_LSVI_IsLSVIUCBRun
import Definitions.hex_18.hex_a4.Def_FoundationsRL_LSVI_Aux
import Theorems.hex_0d.hex_12.Thm_FoundationsRL_LSVI_conc_event_prob
import Theorems.hex_0a.hex_6f.Thm_FoundationsRL_LSVI_conc_to_regression
import Theorems.hex_f0.hex_d3.Thm_FoundationsRL_LSVI_lemma_28_explicit
import Theorems.hex_b9.hex_e1.Thm_FoundationsRL_LSVI_regret_martingale
import Theorems.hex_28.hex_f3.Thm_FoundationsRL_LSVI_regret_decomp
import Theorems.hex_e0.hex_72.Thm_FoundationsRL_LSVI_elliptic_sum
import Theorems.hex_c1.hex_d6.Thm_FoundationsRL_LSVI_final_arith

open MeasureTheory ProbabilityTheory
open FoundationsRL.LSVI

universe u v w

lemma p46_exists_c (K : ℝ) : ∃ c₁ : ℝ, 1 ≤ c₁ ∧
    ∀ c : ℝ, c₁ ≤ c → 4 * K * (1 + Real.log (1 + c)) + 16 / Real.log 2 ≤ c := by
  refine ⟨(12 * |K| + 30) ^ 2, ?_, ?_⟩
  · nlinarith [abs_nonneg K]
  intro c hc
  have hK := abs_nonneg K
  have hc0 : 0 ≤ c := le_trans (by positivity) hc
  set u := Real.sqrt (1 + c) with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = 1 + c := Real.sq_sqrt (by linarith)
  have hupos : 0 < u := Real.sqrt_pos.2 (by linarith)
  have hlog : Real.log (1 + c) ≤ 2 * u := by
    have h1 : Real.log (1 + c) = 2 * Real.log u := by
      rw [← hu2, Real.log_pow]; push_cast; ring
    have h2 := Real.log_le_sub_one_of_pos hupos
    linarith
  have hlog2 : 16 / Real.log 2 ≤ 24 := by
    have := Real.log_two_gt_d9
    rw [div_le_iff₀ (by linarith)]; linarith
  have hub : 12 * |K| + 30 ≤ u := by
    rw [hu]
    calc 12 * |K| + 30 = Real.sqrt ((12 * |K| + 30) ^ 2) := by
          rw [Real.sqrt_sq (by positivity)]
      _ ≤ Real.sqrt (1 + c) := Real.sqrt_le_sqrt (by linarith)
  have hKl : 4 * K * (1 + Real.log (1 + c)) ≤ 4 * |K| * (1 + 2 * u) := by
    have hl0 : 0 ≤ Real.log (1 + c) := Real.log_nonneg (by linarith)
    calc 4 * K * (1 + Real.log (1 + c)) ≤ 4 * |K| * (1 + Real.log (1 + c)) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          linarith [le_abs_self K]
      _ ≤ 4 * |K| * (1 + 2 * u) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
  nlinarith

theorem solution :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, c₀ ≤ c → ∃ C : ℝ,
      ∀ {S : Type u} {A : Type v} [Countable S] {d H T : ℕ} (M : EpisodicMDP S A)
        (ϕ : S → A → EuclideanSpace ℝ (Fin d)) (δ : ℝ)
        {Ω : Type w} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›) (st : ℕ → ℕ → Ω → S) (rw : ℕ → ℕ → Ω → ℝ)
        (θhat : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d)) (pol : ℕ → ℕ → S → Ω → A),
        IsLowRank M H ϕ → 2 ≤ H * T → 0 < δ →
        IsLSVIUCBRun M ϕ (c * (d : ℝ) ^ 2 * Real.log ((H : ℝ) * T / δ)) (2 * Real.sqrt d) H T
          μ 𝓕 st rw θhat pol →
        μ {ω | C * H * Real.sqrt ((d : ℝ) ^ 3 * T * Real.log ((H : ℝ) * T / δ) *
              Real.log (1 + (T : ℝ) / d)) <
            regret M H T (fun t h x => pol t h x ω)} ≤ ENNReal.ofReal δ := by
  obtain ⟨K, hK, hconc⟩ := conc_event_prob.{u, v, w}
  obtain ⟨c₁, hc₁1, hc₁⟩ := p46_exists_c K
  refine ⟨c₁, by linarith, fun c hc => ⟨4 + 4 * Real.sqrt c, ?_⟩⟩
  intro S A _ d H T M ϕ δ Ω _ μ _ 𝓕 st rw θhat pol hM hHT hδ hrun
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · exact (prob_le_one).trans (by rw [ENNReal.one_le_ofReal]; exact hδ1)
  have hc0 : 0 ≤ c := by linarith
  have hH : 1 ≤ H := by
    rcases Nat.eq_zero_or_pos H with h0 | h0
    · simp [h0] at hHT
    · exact h0
  have hT : 1 ≤ T := by
    rcases Nat.eq_zero_or_pos T with h0 | h0
    · simp [h0] at hHT
    · exact h0

  have hd : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · exfalso
      subst h0
      obtain ⟨s0, -⟩ := M.d1.support_nonempty
      have hΩ : Nonempty Ω := by
        by_contra hne
        rw [not_nonempty_iff] at hne
        have := measure_univ (μ := μ)
        simp [Set.univ_eq_empty_iff.2 hne] at this
      obtain ⟨ω0⟩ := hΩ
      obtain ⟨μ', w', hfac⟩ := hM.factor
      have h1 : (1 : ℕ) ∈ Finset.Icc 1 H := Finset.mem_Icc.2 ⟨le_rfl, hH⟩
      have hz : ∀ s', M.P 1 s0 (pol 1 1 s0 ω0) s' = 0 := by
        intro s'
        have := (hfac 1 h1).1 s0 (pol 1 1 s0 ω0) s'
        have hzero : (ϕ s0 (pol 1 1 s0 ω0)) = 0 := Subsingleton.elim _ _
        rw [hzero, inner_zero_left] at this
        exact (ENNReal.toReal_eq_zero_iff _).1 this |>.resolve_right (PMF.apply_ne_top _ _)
      have hsum := (M.P 1 s0 (pol 1 1 s0 ω0)).tsum_coe
      simp [hz] at hsum
    · exact h0
  set L := Real.log ((H : ℝ) * T / δ) with hLdef
  have hL : Real.log 2 ≤ L := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hδ]
    have : (2 : ℝ) ≤ (H : ℝ) * T := by exact_mod_cast hHT
    nlinarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL0 : 0 < L := lt_of_lt_of_le hlog2 hL
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set R := c * (d : ℝ) ^ 2 * L with hRdef
  have hR0 : 0 ≤ R := by positivity
  set C₁ := 4 * K * (1 + Real.log (1 + c)) with hC₁def
  have hlogc : 0 ≤ Real.log (1 + c) := Real.log_nonneg (by linarith)
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hcC : C₁ + 16 / Real.log 2 ≤ c := hc₁ c hc
  set B := K * (1 + Real.log (1 + c)) * (d : ℝ) ^ 2 * L with hBdef
  have hB0 : 0 ≤ B := by positivity
  have h4B : 4 * B + 16 * d ≤ R := by
    have e1 : 4 * B = C₁ * (d : ℝ) ^ 2 * L := by rw [hBdef, hC₁def]; ring
    have e2 : 16 * (d : ℝ) ≤ 16 / Real.log 2 * ((d : ℝ) ^ 2 * L) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      have : (d : ℝ) * Real.log 2 ≤ (d : ℝ) ^ 2 * L := by
        calc (d : ℝ) * Real.log 2 ≤ (d : ℝ) * L := by
              exact mul_le_mul_of_nonneg_left hL (by linarith)
          _ ≤ (d : ℝ) ^ 2 * L := by
              apply mul_le_mul_of_nonneg_right _ hL0.le; nlinarith
      nlinarith
    have e3 : (C₁ + 16 / Real.log 2) * ((d : ℝ) ^ 2 * L) ≤ c * ((d : ℝ) ^ 2 * L) :=
      mul_le_mul_of_nonneg_right hcC (by positivity)
    rw [hRdef, e1]
    nlinarith
  set β := Real.sqrt ((C₁ + 16 / Real.log 2) * (d : ℝ) ^ 2 * L) with hβdef
  have hβ : β ≤ Real.sqrt R := by
    apply Real.sqrt_le_sqrt
    have := mul_le_mul_of_nonneg_right hcC (show (0 : ℝ) ≤ (d : ℝ) ^ 2 * L by positivity)
    rw [hRdef]; nlinarith

  set Bad1 := {ω | ¬ ConcEvent M ϕ H T (fun j k => st j k ω) (fun j k => rw j k ω)
          (fun j k => pol j k (st j k ω) ω) R B} with hBad1
  set Bad2 := {ω | Real.sqrt (2 * T * H * Real.log (2 / δ)) <
        ∑ t ∈ Finset.Icc 1 T, ∑ h ∈ Finset.range H,
          regMart M ϕ R H (fun j k => st j k ω) (fun j k y => pol j k y ω)
            (fun j k => θhat j k ω) t h} with hBad2
  have hP1 : μ Bad1 ≤ ENNReal.ofReal (δ / 2) :=
    hconc M ϕ R (2 * Real.sqrt d) δ c μ 𝓕 st rw θhat pol hM hHT hδ hδ1 (by linarith) hrun
  have hP2 : μ Bad2 ≤ ENNReal.ofReal (δ / 2) :=
    regret_martingale M ϕ R (2 * Real.sqrt d) δ μ 𝓕 st rw θhat pol hM hδ hδ1 hrun
  have hsub : {ω | (4 + 4 * Real.sqrt c) * H * Real.sqrt ((d : ℝ) ^ 3 * T *
        Real.log ((H : ℝ) * T / δ) * Real.log (1 + (T : ℝ) / d)) <
        regret M H T (fun t h x => pol t h x ω)} ⊆ Bad1 ∪ Bad2 := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨hn1, hn2⟩ := hnot
    have hcω : ConcEvent M ϕ H T (fun j k => st j k ω) (fun j k => rw j k ω)
        (fun j k => pol j k (st j k ω) ω) R B := by
      by_contra h; exact hn1 h
    have hmω : ∑ t ∈ Finset.Icc 1 T, ∑ h ∈ Finset.range H,
          regMart M ϕ R H (fun j k => st j k ω) (fun j k y => pol j k y ω)
            (fun j k => θhat j k ω) t h ≤ Real.sqrt (2 * T * H * Real.log (2 / δ)) := by
      by_contra h; exact hn2 (lt_of_not_ge h)
    have htr := hrun.trace ω
    have hreg := conc_to_regression M ϕ hM R B hB0 h4B (fun j k => st j k ω)
      (fun j k => rw j k ω) (fun j k => θhat j k ω) (fun j k y => pol j k y ω) htr hcω
    have hreg' : ∀ t ∈ Finset.Icc 1 T, ∀ h ∈ Finset.Icc 1 H,
        ∑ i ∈ Finset.Ico 1 t,
          (inner ℝ (ϕ (st i h ω) (pol i h (st i h ω) ω)) (θhat t h ω) -
            M.bellman h
              (Qbar ϕ (c * (d : ℝ) ^ 2 * Real.log ((H : ℝ) * T / δ)) H (fun j k => st j k ω)
                (fun j k => pol j k (st j k ω) ω) (fun j k => θhat j k ω) t (h + 1))
              (st i h ω) (pol i h (st i h ω) ω)) ^ 2
        ≤ C₁ * (d : ℝ) ^ 2 * Real.log ((H : ℝ) * T / δ) := by
      intro t ht h hh
      have := hreg t ht h hh
      have e1 : 4 * B = C₁ * (d : ℝ) ^ 2 * L := by rw [hBdef, hC₁def]; ring
      rw [e1] at this
      exact this
    have h28 := lemma_28_explicit M ϕ δ C₁ c (fun j k => st j k ω) (fun j k => rw j k ω)
      (fun j k => θhat j k ω) (fun j k y => pol j k y ω) hC₁0 hcC hM hHT hδ hδ1 htr hreg'
    have hdec := regret_decomp M ϕ hM R β hR0 hβ (fun j k => st j k ω) (fun j k => rw j k ω)
      (fun j k => θhat j k ω) (fun j k y => pol j k y ω) htr
      (fun t ht h hh x b => (h28 t ht h hh x b).1) (fun t ht h hh x b => (h28 t ht h hh x b).2)
    have hell : ∀ h ∈ Finset.Icc 1 H,
        ∑ t ∈ Finset.Icc 1 T, min 1 (2 * Real.sqrt R *
          ellNorm (gram ϕ (fun j k => st j k ω) (fun j k => pol j k (st j k ω) ω) t h)
            (ϕ (st t h ω) (pol t h (st t h ω) ω))) ≤
        (1 + 2 * Real.sqrt R) * Real.sqrt (2 * d * T * Real.log (1 + (T : ℝ) / d)) :=
      fun h _ => elliptic_sum hd ϕ hM.feature_norm (fun j k => st j k ω)
        (fun j k => pol j k (st j k ω) ω) h T (2 * Real.sqrt R) (by positivity)
    have hsum1 : ∑ t ∈ Finset.Icc 1 T, ∑ h ∈ Finset.Icc 1 H,
        min 1 (2 * Real.sqrt R *
          ellNorm (gram ϕ (fun j k => st j k ω) (fun j k => pol j k (st j k ω) ω) t h)
            (ϕ (st t h ω) (pol t h (st t h ω) ω))) ≤
        (H : ℝ) * ((1 + 2 * Real.sqrt R) *
          Real.sqrt (2 * d * T * Real.log (1 + (T : ℝ) / d))) := by
      rw [Finset.sum_comm]
      calc _ ≤ ∑ h ∈ Finset.Icc 1 H, (1 + 2 * Real.sqrt R) *
              Real.sqrt (2 * d * T * Real.log (1 + (T : ℝ) / d)) := Finset.sum_le_sum hell
        _ = _ := by simp
    have harith := final_arith d H T hd hHT δ c hδ hδ1 hc0
    have hω' : (4 + 4 * Real.sqrt c) * H * Real.sqrt ((d : ℝ) ^ 3 * T *
        Real.log ((H : ℝ) * T / δ) * Real.log (1 + (T : ℝ) / d)) <
        regret M H T (fun t h x => pol t h x ω) := hω
    have : regret M H T (fun t h x => pol t h x ω) ≤
        (4 + 4 * Real.sqrt c) * H * Real.sqrt ((d : ℝ) ^ 3 * T *
          Real.log ((H : ℝ) * T / δ) * Real.log (1 + (T : ℝ) / d)) := by
      refine hdec.trans ?_
      refine le_trans (add_le_add hsum1 hmω) ?_
      exact harith
    linarith
  calc μ {ω | (4 + 4 * Real.sqrt c) * H * Real.sqrt ((d : ℝ) ^ 3 * T *
        Real.log ((H : ℝ) * T / δ) * Real.log (1 + (T : ℝ) / d)) <
        regret M H T (fun t h x => pol t h x ω)}
      ≤ μ (Bad1 ∪ Bad2) := measure_mono hsub
    _ ≤ μ Bad1 + μ Bad2 := measure_union_le _ _
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add hP1 hP2
    _ = ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
