-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_price_convergence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:57:27.065755+00:00
-- url     : https://prove2.me/submissions/c87fbea7-ecc3-47b2-99fc-696a8b2baaad

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_b2.hex_0a.Thm_CarbonPricingTraffic_section_5_3_market_equilibrium_feasible
import Theorems.hex_10.hex_3b.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (hfeas : ∃ y ∈ N.feasible, N.Respects (Inst.constExt g) B y)
    (α : ℝ) (hα : 0 < α) (hαC : α * ∑ j, ∑ ip, g j ip ^ 2 < 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∃ lb : J → ℝ, ∃ xb : N.Flow, (∀ j, 0 ≤ lb j) ∧ xb ∈ N.WE τ (Inst.constExt g) lb ∧
      N.Respects (Inst.constExt g) B xb ∧
      (∀ j, lb j * (Inst.totalExt (Inst.constExt g) j xb - B j) = 0) ∧
      Filter.Tendsto lam Filter.atTop (nhds lb) ∧
      Filter.Tendsto (fun k => ∑ ip, (xs (lam k) ip - xb ip) ^ 2) Filter.atTop (nhds 0) := by
  set C := ∑ j, ∑ ip, g j ip ^ 2 with hC
  set Gt : J → N.Flow → ℝ := fun j x => Inst.totalExt (Inst.constExt g) j x with hGt
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j; cases k with
    | zero => exact h0 j
    | succ k => rw [hstep k j]; exact le_max_left _ _
  obtain ⟨ls, hls, xstar, hxstar, hresp, hcs⟩ :=
    section_5_3_market_equilibrium_feasible N τ hτ g B hfeas
  have hcs' : ∀ j, ls j * (B j - Gt j xstar) = 0 := by
    intro j; have := hcs j; simp only [hGt]; linarith
  obtain ⟨hF, hconv⟩ := section_7_multi_pollutant_trial_and_error N τ μ hμ hsm g B α hα xs hxs
    ls hls xstar hxstar hresp hcs' lam h0 hstep
  have hE := hconv hαC
  have hc0 : 0 ≤ α * (2 * μ - α * C) := mul_nonneg hα.le (by linarith)
  set E : ℕ → ℝ := fun k => ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 with hEdef
  have hE0 : ∀ k, 0 ≤ E k := fun k => Finset.sum_nonneg fun ip _ => sq_nonneg _
  -- Fejér with respect to ls: bounded prices
  have hDanti : ∀ k, ∑ j, (lam k j - ls j) ^ 2 ≤ ∑ j, (lam 0 j - ls j) ^ 2 := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have := hF k
      have : 0 ≤ α * (2 * μ - α * C) * E k := mul_nonneg hc0 (hE0 k)
      linarith
  set R := Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2)
  have hball : ∀ k, lam k ∈ Metric.closedBall ls R := by
    intro k
    rw [Metric.mem_closedBall, dist_pi_le_iff (Real.sqrt_nonneg _)]
    intro j
    rw [Real.dist_eq]
    apply Real.abs_le_sqrt
    calc (lam k j - ls j) ^ 2 ≤ ∑ j', (lam k j' - ls j') ^ 2 :=
          Finset.single_le_sum (f := fun j' => (lam k j' - ls j') ^ 2)
            (fun j' _ => sq_nonneg _) (Finset.mem_univ j)
      _ ≤ _ := hDanti k
  obtain ⟨lb, -, φ, hφ, hlim⟩ :=
    tendsto_subseq_of_bounded Metric.isBounded_closedBall hball
  have hlimj : ∀ j, Filter.Tendsto (fun k => lam (φ k) j) Filter.atTop (nhds (lb j)) :=
    fun j => (continuous_apply j).continuousAt.tendsto.comp hlim
  have hlb0 : ∀ j, 0 ≤ lb j := fun j =>
    ge_of_tendsto (hlimj j) (Filter.Eventually.of_forall fun k => hnn (φ k) j)
  -- emissions converge to those of xstar
  have hGconv : ∀ j, Filter.Tendsto (fun k => Gt j (xs (lam k))) Filter.atTop
      (nhds (Gt j xstar)) := by
    intro j
    set Kj := ∑ ip, g j ip ^ 2
    have hdiff : ∀ k, Gt j (xs (lam k)) - Gt j xstar =
        ∑ ip, g j ip * (xs (lam k) ip - xstar ip) := by
      intro k
      simp only [hGt, Inst.totalExt, Inst.constExt, ← Finset.sum_sub_distrib, mul_sub]
    have hsq : Filter.Tendsto (fun k => (Gt j (xs (lam k)) - Gt j xstar) ^ 2)
        Filter.atTop (nhds 0) := by
      have hlim' : Filter.Tendsto (fun k => Kj * E k) Filter.atTop (nhds 0) := by
        simpa using hE.const_mul Kj
      refine squeeze_zero (fun k => sq_nonneg _) (fun k => ?_) hlim'
      rw [hdiff k]
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have habs : Filter.Tendsto (fun k => |Gt j (xs (lam k)) - Gt j xstar|)
        Filter.atTop (nhds 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hsq
      simp only [Real.sqrt_zero] at this
      refine this.congr fun k => ?_
      simp [Function.comp, Real.sqrt_sq_eq_abs]
    have h0' : Filter.Tendsto (fun k => Gt j (xs (lam k)) - Gt j xstar) Filter.atTop (nhds 0) :=
      squeeze_zero_norm (fun k => (Real.norm_eq_abs _).le) habs
    simpa using h0'.add_const (Gt j xstar)
  -- the equilibrium at the cluster point is xstar
  have hxlb : xs lb = xstar := by
    set Fd := ∑ ip, (xs lb ip - xstar ip) ^ 2
    have hlip : ∀ k, μ ^ 2 * ∑ ip, (xs lb ip - xs (lam (φ k)) ip) ^ 2 ≤
        ∑ ip, (∑ j, (lb j - lam (φ k) j) * g j ip) ^ 2 := fun k =>
      (lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g (lam (φ k)) lb (xs (lam (φ k)))
        (xs lb) (hxs _ (hnn (φ k))) (hxs lb hlb0)).2
    have hRcont : Continuous (fun l : J → ℝ => ∑ ip, (∑ j, (lb j - l j) * g j ip) ^ 2) := by
      fun_prop
    have hR : Filter.Tendsto (fun k => ∑ ip, (∑ j, (lb j - lam (φ k) j) * g j ip) ^ 2)
        Filter.atTop (nhds 0) := by
      have := (hRcont.tendsto lb).comp hlim
      simpa [Function.comp_def] using this
    have hbound : ∀ k, Fd ≤ 2 * (∑ ip, (∑ j, (lb j - lam (φ k) j) * g j ip) ^ 2) / μ ^ 2 +
        2 * E (φ k) := by
      intro k
      have h1 : Fd ≤ 2 * ∑ ip, (xs lb ip - xs (lam (φ k)) ip) ^ 2 + 2 * E (φ k) := by
        simp only [Fd, hEdef, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun ip _ => by
          nlinarith [sq_nonneg (xs lb ip - 2 * xs (lam (φ k)) ip + xstar ip)]
      have h2 : ∑ ip, (xs lb ip - xs (lam (φ k)) ip) ^ 2 ≤
          (∑ ip, (∑ j, (lb j - lam (φ k) j) * g j ip) ^ 2) / μ ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; linarith [hlip k]
      have : 2 * ∑ ip, (xs lb ip - xs (lam (φ k)) ip) ^ 2 ≤
          2 * (∑ ip, (∑ j, (lb j - lam (φ k) j) * g j ip) ^ 2) / μ ^ 2 := by
        rw [mul_div_assoc]; linarith
      linarith
    have hlimb : Filter.Tendsto (fun k => 2 * (∑ ip, (∑ j, (lb j - lam (φ k) j) * g j ip) ^ 2) /
        μ ^ 2 + 2 * E (φ k)) Filter.atTop (nhds 0) := by
      have h1 := (hR.const_mul 2).div_const (μ ^ 2)
      have h2 := (hE.comp hφ.tendsto_atTop).const_mul 2
      simpa using h1.add h2
    have hFd : Fd ≤ 0 := ge_of_tendsto' hlimb hbound
    have hFd0 : Fd = 0 := le_antisymm hFd (Finset.sum_nonneg fun ip _ => sq_nonneg _)
    funext ip
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun ip _ => sq_nonneg _)).mp hFd0 ip
      (Finset.mem_univ ip)
    have := pow_eq_zero_iff (two_ne_zero) |>.mp this
    linarith
  have hxlbWE : xstar ∈ N.WE τ (Inst.constExt g) lb := by rw [← hxlb]; exact hxs lb hlb0
  -- complementary slackness at the cluster point
  have hcslb : ∀ j, lb j * (Gt j xstar - B j) = 0 := by
    intro j
    rcases eq_or_lt_of_le (hresp j) with heq | hlt
    · change Gt j xstar = B j at heq
      rw [heq, sub_self, mul_zero]
    change Gt j xstar < B j at hlt
    set c := B j - Gt j xstar with hcdef
    have hcpos : 0 < c := by simp only [c]; linarith
    set d := α * (c / 2)
    have hd : 0 < d := mul_pos hα (by linarith)
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
      ((hGconv j).eventually (gt_mem_nhds (show Gt j xstar < B j - c / 2 by
        simp only [c]; linarith)))
    have hdec : ∀ k, K ≤ k → lam (k + 1) j ≤ max 0 (lam k j - d) := by
      intro k hk
      rw [hstep k j]
      apply max_le_max le_rfl
      have := hK k hk
      have : α * (Gt j (xs (lam k)) - B j) ≤ α * (-(c / 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) hα.le
      change lam k j + α * (Gt j (xs (lam k)) - B j) ≤ lam k j - d
      simp only [d]; linarith
    have hiter : ∀ i : ℕ, lam (K + i) j ≤ max 0 (lam K j - i * d) := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        have h1 := hdec (K + i) (Nat.le_add_right K i)
        rw [← add_assoc]
        refine h1.trans (max_le (le_max_left _ _) ?_)
        rcases le_total 0 (lam K j - i * d) with ha | ha
        · rw [max_eq_right ha] at ih
          push_cast
          exact le_max_of_le_right (by linarith)
        · rw [max_eq_left ha] at ih
          exact le_max_of_le_left (by linarith)
    obtain ⟨n, hn⟩ := exists_nat_gt (lam K j / d)
    have hzero : ∀ k, K + n ≤ k → lam k j = 0 := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        have h := hiter n
        have : lam K j - n * d ≤ 0 := by
          rw [div_lt_iff₀ hd] at hn; linarith
        rw [max_eq_left this] at h
        exact le_antisymm h (hnn _ j)
      | succ k hk ih =>
        have h := hdec k (le_trans (Nat.le_add_right K n) hk)
        rw [ih, zero_sub, max_eq_left (by linarith)] at h
        exact le_antisymm h (hnn _ j)
    have hev : ∀ᶠ k in Filter.atTop, lam (φ k) j = 0 := by
      rw [Filter.eventually_atTop]
      exact ⟨K + n, fun k hk => hzero (φ k) (le_trans hk (hφ.id_le k))⟩
    have hlb : lb j = 0 :=
      tendsto_nhds_unique (hlimj j) (tendsto_const_nhds.congr' (hev.mono fun k hk => hk.symm))
    rw [hlb, zero_mul]
  -- Fejér with respect to lb: the whole sequence converges
  have hcs2 : ∀ j, lb j * (B j - Gt j xstar) = 0 := by
    intro j; have := hcslb j; linarith
  obtain ⟨hF2, -⟩ := section_7_multi_pollutant_trial_and_error N τ μ hμ hsm g B α hα xs hxs
    lb hlb0 xstar hxlbWE hresp hcs2 lam h0 hstep
  set D : ℕ → ℝ := fun k => ∑ j, (lam k j - lb j) ^ 2 with hDdef
  have hD0 : ∀ k, 0 ≤ D k := fun k => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hDmono : Antitone D := by
    apply antitone_nat_of_succ_le
    intro k
    have := hF2 k
    have : 0 ≤ α * (2 * μ - α * C) * E k := mul_nonneg hc0 (hE0 k)
    simp only [hDdef]; linarith
  have hDsub : Filter.Tendsto (fun k => D (φ k)) Filter.atTop (nhds 0) := by
    have hcont : Continuous (fun l : J → ℝ => ∑ j, (l j - lb j) ^ 2) := by fun_prop
    have := (hcont.tendsto lb).comp hlim
    simpa [Function.comp_def] using this
  have hDlim : Filter.Tendsto D Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hDsub) ε hε
    refine ⟨φ N0, fun n hn => ?_⟩
    have h1 := hN0 N0 le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hD0 _)] at h1 ⊢
    exact lt_of_le_of_lt (hDmono hn) h1
  have hlamlim : Filter.Tendsto lam Filter.atTop (nhds lb) := by
    rw [tendsto_pi_nhds]
    intro j
    have hsq : ∀ k, |lam k j - lb j| ≤ Real.sqrt (D k) := fun k =>
      Real.abs_le_sqrt (Finset.single_le_sum (f := fun j' => (lam k j' - lb j') ^ 2)
        (fun j' _ => sq_nonneg _) (Finset.mem_univ j))
    have hs : Filter.Tendsto (fun k => Real.sqrt (D k)) Filter.atTop (nhds 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hDlim
      simpa [Function.comp_def] using this
    have : Filter.Tendsto (fun k => lam k j - lb j) Filter.atTop (nhds 0) :=
      squeeze_zero_norm (fun k => (Real.norm_eq_abs _).le.trans (hsq k)) hs
    simpa using this.add_const (lb j)
  exact ⟨lb, xstar, hlb0, hxlbWE, hresp, hcslb, hlamlim, hE⟩
