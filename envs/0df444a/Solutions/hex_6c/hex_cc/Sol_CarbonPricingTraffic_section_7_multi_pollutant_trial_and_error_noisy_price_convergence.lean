-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_noisy_price_convergence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:34:54.736433+00:00
-- url     : https://prove2.me/submissions/6add0b9d-170c-4893-ba34-030551d64913

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_b2.hex_0a.Thm_CarbonPricingTraffic_section_5_3_market_equilibrium_feasible
import Theorems.hex_95.hex_9c.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_noisy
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
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = max 0 (lam k j + α * (obs k j - B j)))
    (hnoise : Summable fun k =>
      Real.sqrt (∑ j, (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2)) :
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
  set ν : ℕ → ℝ := fun k => Real.sqrt (∑ j, (obs k j - Gt j (xs (lam k))) ^ 2) with hν
  have hν0 : ∀ k, 0 ≤ ν k := fun k => Real.sqrt_nonneg _
  have hNT := section_7_multi_pollutant_trial_and_error_noisy N τ μ hμ hsm g B α hα xs hxs
  -- per-step quasi-Fejér inequality with respect to any market equilibrium
  have qf : ∀ (l : J → ℝ), (∀ j, 0 ≤ l j) → ∀ x : N.Flow, x ∈ N.WE τ (Inst.constExt g) l →
      (∀ j, Inst.totalExt (Inst.constExt g) j x ≤ B j) →
      (∀ j, l j * (B j - Inst.totalExt (Inst.constExt g) j x) = 0) →
      ∀ k, Real.sqrt (∑ j, (lam (k + 1) j - l j) ^ 2) ≤
        Real.sqrt (∑ j, (lam k j - l j) ^ 2) + α * ν k := by
    intro l hl x hx hxB hxcs k
    have hsh := (hNT l hl x hx hxB hxcs (fun n => lam (n + k))
      (fun j => by simp only [zero_add]; exact hnn k j) (fun n => obs (n + k))
      (fun n j => by rw [Nat.add_right_comm]; exact hstep (n + k) j)
      ((summable_nat_add_iff k).mpr hnoise)).1 hαC.le 1
    simp only [Finset.sum_range_one, zero_add] at hsh
    rw [show 1 + k = k + 1 by omega] at hsh
    exact hsh
  obtain ⟨hF, hconv⟩ := hNT ls hls xstar hxstar hresp hcs' lam h0 obs hstep hnoise
  have hE := hconv hαC
  set E : ℕ → ℝ := fun k => ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 with hEdef
  have hE0 : ∀ k, 0 ≤ E k := fun k => Finset.sum_nonneg fun ip _ => sq_nonneg _
  set S := ∑' k, ν k with hS
  have hpartS : ∀ n, ∑ k ∈ Finset.range n, ν k ≤ S := fun n =>
    hnoise.sum_le_tsum _ (fun k _ => hν0 k)
  set R := Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2) + α * S
  have hball : ∀ k, lam k ∈ Metric.closedBall ls R := by
    intro k
    have hR0 : 0 ≤ R := by
      have : 0 ≤ S := tsum_nonneg hν0
      positivity
    rw [Metric.mem_closedBall, dist_pi_le_iff hR0]
    intro j
    rw [Real.dist_eq]
    have h1 : |lam k j - ls j| ≤ Real.sqrt (∑ j', (lam k j' - ls j') ^ 2) :=
      Real.abs_le_sqrt (Finset.single_le_sum (f := fun j' => (lam k j' - ls j') ^ 2)
        (fun j' _ => sq_nonneg _) (Finset.mem_univ j))
    have h2 := hF hαC.le k
    have h3 := mul_le_mul_of_nonneg_left (hpartS k) hα.le
    linarith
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
  -- observations converge to the emissions of xstar
  have hνlim : Filter.Tendsto ν Filter.atTop (nhds 0) := hnoise.tendsto_atTop_zero
  have hObs : ∀ j, Filter.Tendsto (fun k => obs k j) Filter.atTop (nhds (Gt j xstar)) := by
    intro j
    have hb : ∀ k, |obs k j - Gt j (xs (lam k))| ≤ ν k := fun k =>
      Real.abs_le_sqrt (Finset.single_le_sum
        (f := fun j' => (obs k j' - Gt j' (xs (lam k))) ^ 2)
        (fun j' _ => sq_nonneg _) (Finset.mem_univ j))
    have h1 : Filter.Tendsto (fun k => obs k j - Gt j (xs (lam k))) Filter.atTop (nhds 0) :=
      squeeze_zero_norm (fun k => (Real.norm_eq_abs _).le.trans (hb k)) hνlim
    have := h1.add (hGconv j)
    simpa using this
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
      ((hObs j).eventually (gt_mem_nhds (show Gt j xstar < B j - c / 2 by
        simp only [c]; linarith)))
    have hdec : ∀ k, K ≤ k → lam (k + 1) j ≤ max 0 (lam k j - d) := by
      intro k hk
      rw [hstep k j]
      apply max_le_max le_rfl
      have := hK k hk
      have : α * (obs k j - B j) ≤ α * (-(c / 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) hα.le
      show lam k j + α * (obs k j - B j) ≤ lam k j - d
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
  -- quasi-Fejér with respect to lb: the whole sequence converges
  have hcs2 : ∀ j, lb j * (B j - Gt j xstar) = 0 := by
    intro j; have := hcslb j; linarith
  set a : ℕ → ℝ := fun k => Real.sqrt (∑ j, (lam k j - lb j) ^ 2) with hadef
  have ha0 : ∀ k, 0 ≤ a k := fun k => Real.sqrt_nonneg _
  have hstepa : ∀ k, a (k + 1) ≤ a k + α * ν k := qf lb hlb0 xstar hxlbWE hresp hcs2
  set b : ℕ → ℝ := fun k => a k - α * ∑ i ∈ Finset.range k, ν i with hbdef
  have hbanti : Antitone b := by
    apply antitone_nat_of_succ_le
    intro k
    simp only [hbdef, Finset.sum_range_succ]
    linarith [hstepa k]
  have hbbdd : BddBelow (Set.range b) := ⟨-(α * S), by
    rintro _ ⟨k, rfl⟩
    have := mul_le_mul_of_nonneg_left (hpartS k) hα.le
    simp only [hbdef]; linarith [ha0 k]⟩
  have hblim := tendsto_atTop_ciInf hbanti hbbdd
  have hpslim : Filter.Tendsto (fun k => α * ∑ i ∈ Finset.range k, ν i) Filter.atTop
      (nhds (α * S)) := hnoise.hasSum.tendsto_sum_nat.const_mul α
  have halim : Filter.Tendsto a Filter.atTop (nhds ((⨅ k, b k) + α * S)) := by
    have := hblim.add hpslim
    refine this.congr fun k => ?_
    simp only [hbdef]; ring
  have hasub : Filter.Tendsto (fun k => a (φ k)) Filter.atTop (nhds 0) := by
    have hcont : Continuous (fun l : J → ℝ => Real.sqrt (∑ j, (l j - lb j) ^ 2)) := by fun_prop
    have := (hcont.tendsto lb).comp hlim
    simpa [Function.comp_def] using this
  have hL : (⨅ k, b k) + α * S = 0 :=
    tendsto_nhds_unique (halim.comp hφ.tendsto_atTop) hasub
  rw [hL] at halim
  have hlamlim : Filter.Tendsto lam Filter.atTop (nhds lb) := by
    rw [tendsto_pi_nhds]
    intro j
    have hsq : ∀ k, |lam k j - lb j| ≤ a k := fun k =>
      Real.abs_le_sqrt (Finset.single_le_sum (f := fun j' => (lam k j' - lb j') ^ 2)
        (fun j' _ => sq_nonneg _) (Finset.mem_univ j))
    have : Filter.Tendsto (fun k => lam k j - lb j) Filter.atTop (nhds 0) :=
      squeeze_zero_norm (fun k => (Real.norm_eq_abs _).le.trans (hsq k)) halim
    simpa using this.add_const (lb j)
  exact ⟨lb, xstar, hlb0, hxlbWE, hresp, hcslb, hlamlim, hE⟩
