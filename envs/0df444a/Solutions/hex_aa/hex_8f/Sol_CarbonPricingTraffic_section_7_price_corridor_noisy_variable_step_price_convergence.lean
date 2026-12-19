-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_noisy_variable_step_price_convergence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:55:31.552313+00:00
-- url     : https://prove2.me/submissions/e02734a2-4632-4287-b022-638c2f0380b7

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_da.hex_21.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_variable_step
import Theorems.hex_8c.hex_fa.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_variable_step_flow_convergence
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (α : ℕ → ℝ) (hα : ∀ k, 0 < α k)
    (hαC : ∀ k, α k * ∑ j, ∑ ip, g j ip ^ 2 ≤ μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α k * (obs k j - B j))))
    (V : ℝ) (hV : ∀ k,
      Real.sqrt (∑ j, (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ V)
    (S : ℝ) (hS : ∀ n, ∑ k ∈ Finset.range n, α k *
        Real.sqrt (∑ j, (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ S)
    (hdiv : ¬ Summable α) :
    ∃ lb : J → ℝ, (∀ j, lo j ≤ lb j ∧ lb j ≤ hi j) ∧ xstar ∈ N.WE τ (Inst.constExt g) lb ∧
      (∀ j, lo j < lb j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar) ∧
      (∀ j, lb j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j) ∧
      Filter.Tendsto lam Filter.atTop (nhds lb) := by
  have hlohi : ∀ j, lo j ≤ hi j := fun j => (hlsb j).1.trans (hlsb j).2
  have hbox : ∀ k j, lo j ≤ lam (k + 1) j ∧ lam (k + 1) j ≤ hi j := by
    intro k j
    rw [hstep k j]
    exact ⟨le_min (hlohi j) (le_max_left _ _), min_le_left _ _⟩
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => exact (hlo j).trans (hbox k j).1
  have hαC2 : ∀ k, α k * ∑ j, ∑ ip, g j ip ^ 2 ≤ 2 * μ := fun k => (hαC k).trans (by linarith)
  have hE := section_7_price_corridor_noisy_variable_step_flow_convergence N τ μ hμ
    hsm g B α hα hαC xs hxs ls xstar hxstar lo hi hlo hlsb hup hdown lam h0 obs hstep V hV S hS hdiv
  set Gt : J → N.Flow → ℝ := fun j x => Inst.totalExt (Inst.constExt g) j x with hGt
  set E : ℕ → ℝ := fun k => ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 with hEdef
  have hE0 : ∀ k, 0 ≤ E k := fun k => Finset.sum_nonneg fun ip _ => sq_nonneg _
  set ν : ℕ → ℝ := fun k => Real.sqrt (∑ j, (obs k j - Gt j (xs (lam k))) ^ 2) with hν
  set a : ℕ → ℝ := fun k => α k * ν k with ha
  have ha0 : ∀ k, 0 ≤ a k := fun k => mul_nonneg (hα k).le (Real.sqrt_nonneg _)
  set s : ℕ → ℝ := fun n => ∑ k ∈ Finset.range n, a k with hs
  have hsS : ∀ n, s n ≤ S := hS
  have hsmono : Monotone s := by
    apply monotone_nat_of_le_succ
    intro n
    simp only [hs, Finset.sum_range_succ]
    linarith [ha0 n]
  set L := ⨆ n, s n with hL
  have hbdd : BddAbove (Set.range s) := ⟨S, by rintro _ ⟨n, rfl⟩; exact hsS n⟩
  have hsL : Filter.Tendsto s Filter.atTop (nhds L) := tendsto_atTop_ciSup hsmono hbdd
  have hsleL : ∀ n, s n ≤ L := fun n => le_ciSup hbdd n
  have hνj : ∀ k j, |obs k j - Gt j (xs (lam k))| ≤ ν k := fun k j =>
    Real.abs_le_sqrt (Finset.single_le_sum (f := fun j' => (obs k j' - Gt j' (xs (lam k))) ^ 2)
      (fun j' _ => sq_nonneg _) (Finset.mem_univ j))
  -- quasi-Fejér from any index, with respect to any corridor-equilibrium price
  have hqf : ∀ l : J → ℝ, (∀ j, lo j ≤ l j ∧ l j ≤ hi j) → xstar ∈ N.WE τ (Inst.constExt g) l →
      (∀ j, lo j < l j → B j ≤ Gt j xstar) → (∀ j, l j < hi j → Gt j xstar ≤ B j) → ∀ m n,
      Real.sqrt (∑ j, (lam (m + n) j - l j) ^ 2) ≤ Real.sqrt (∑ j, (lam m j - l j) ^ 2) +
        (s (m + n) - s m) := by
    intro l hl hlWE hlu hld m n
    have h := section_7_price_corridor_noisy_variable_step N τ μ hμ hsm g B
      (fun k => α (m + k)) (fun k => hα (m + k)) (fun k => hαC2 (m + k)) xs hxs l xstar hlWE
      lo hi hlo hl hlu hld (fun k => lam (m + k)) (fun j => hnn m j) (fun k => obs (m + k))
      (fun k j => by rw [← add_assoc]; exact hstep (m + k) j) n
    have hsum : ∑ k ∈ Finset.range n, α (m + k) *
        Real.sqrt (∑ j, (obs (m + k) j - Inst.totalExt (Inst.constExt g) j (xs (lam (m + k)))) ^ 2)
        = s (m + n) - s m := by
      have := Finset.sum_range_add a m n
      simp only [hs]
      rw [this]
      simp [ha, hν, hGt]
    rw [hsum] at h
    simpa using h
  -- bounded prices
  have hball : ∀ k, lam k ∈ Metric.closedBall ls (Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2) + S) := by
    intro k
    have h := hqf ls hlsb hxstar hup hdown 0 k
    simp only [zero_add] at h
    have hs0 : s 0 = 0 := by simp [hs]
    have hS0 : 0 ≤ S := by have := hsS 0; rw [hs0] at this; exact this
    rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity)]
    intro j
    rw [Real.dist_eq]
    have h1 : |lam k j - ls j| ≤ Real.sqrt (∑ j, (lam k j - ls j) ^ 2) :=
      Real.abs_le_sqrt (Finset.single_le_sum (f := fun j' => (lam k j' - ls j') ^ 2)
        (fun j' _ => sq_nonneg _) (Finset.mem_univ j))
    linarith [hsS k]
  obtain ⟨lb, -, φ, hφ, hlim⟩ :=
    tendsto_subseq_of_bounded Metric.isBounded_closedBall hball
  have hlimj : ∀ j, Filter.Tendsto (fun k => lam (φ k) j) Filter.atTop (nhds (lb j)) :=
    fun j => (continuous_apply j).continuousAt.tendsto.comp hlim
  have hboxφ : ∀ j, ∀ᶠ k in Filter.atTop, lo j ≤ lam (φ k) j ∧ lam (φ k) j ≤ hi j := by
    intro j
    rw [Filter.eventually_atTop]
    refine ⟨1, fun k hk => ?_⟩
    have h1 : 1 ≤ φ k := le_trans hk (hφ.id_le k)
    obtain ⟨m, hm⟩ : ∃ m, φ k = m + 1 := ⟨φ k - 1, by omega⟩
    rw [hm]; exact hbox m j
  have hlbb : ∀ j, lo j ≤ lb j ∧ lb j ≤ hi j := fun j =>
    ⟨ge_of_tendsto (hlimj j) ((hboxφ j).mono fun k hk => hk.1),
      le_of_tendsto (hlimj j) ((hboxφ j).mono fun k hk => hk.2)⟩
  have hlb0 : ∀ j, 0 ≤ lb j := fun j => (hlo j).trans (hlbb j).1
  have htail : ∀ K0 : ℕ, ∀ M : ℝ, ∃ n : ℕ, M < ∑ k ∈ Finset.Ico K0 (K0 + n), α k := by
    intro K0 M
    have hT := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun k => (hα k).le)).mp hdiv
    obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.mp
      (hT.eventually (Filter.eventually_gt_atTop (M + ∑ k ∈ Finset.range K0, α k)))
    refine ⟨n0, ?_⟩
    have h := hn0 (K0 + n0) (by omega)
    have hs' := Finset.sum_range_add_sum_Ico α (show K0 ≤ K0 + n0 by omega)
    linarith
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
  -- corridor conditions at the cluster point
  have hupb : ∀ j, lo j < lb j → B j ≤ Gt j xstar := by
    intro j hj
    by_contra hcon
    push Not at hcon
    set c := B j - Gt j xstar with hcdef
    have hcpos : 0 < c := by simp only [c]; linarith
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
      ((hGconv j).eventually (gt_mem_nhds (show Gt j xstar < B j - c / 2 by
        simp only [c]; linarith)))
    have hdec : ∀ k, K ≤ k → lam (k + 1) j ≤ max (lo j) (lam k j - α k * (c / 2)) + a k := by
      intro k hk
      rw [hstep k j]
      refine (min_le_right _ _).trans ?_
      have h1 := hK k hk
      have h2 := (abs_le.mp (hνj k j)).2
      have h3 : α k * (obs k j - B j) ≤ α k * (-(c / 2)) + a k := by
        have : obs k j - B j ≤ -(c / 2) + ν k := by linarith
        have := mul_le_mul_of_nonneg_left this (hα k).le
        simp only [ha]; linarith
      refine max_le (by linarith [le_max_left (lo j) (lam k j - α k * (c / 2)), ha0 k]) ?_
      linarith [le_max_right (lo j) (lam k j - α k * (c / 2))]
    have hsmall : ∀ ε > 0, ∀ᶠ k in Filter.atTop, lam k j ≤ lo j + ε := by
      intro ε hε
      obtain ⟨K1, hK1⟩ := Filter.eventually_atTop.mp
        (hsL.eventually (lt_mem_nhds (show L - ε < L by linarith)))
      set K' := max K K1 with hK'
      set v : ℕ → ℝ := fun k => lam k j - s k + s K' with hv
      have hvstep : ∀ k, K' ≤ k → v (k + 1) ≤ max (lo j) (v k - α k * (c / 2)) := by
        intro k hk
        have h := hdec k (le_trans (le_max_left _ _) hk)
        have hsk : s (k + 1) = s k + a k := by simp only [hs, Finset.sum_range_succ]
        have hsK : s K' ≤ s k := hsmono hk
        simp only [hv, hsk]
        rcases le_total (lo j) (lam k j - α k * (c / 2)) with hh | hh
        · rw [max_eq_right hh] at h
          exact le_max_of_le_right (by linarith)
        · rw [max_eq_left hh] at h
          exact le_max_of_le_left (by linarith)
      have hiter : ∀ i : ℕ, v (K' + i) ≤
          max (lo j) (v K' - (∑ k ∈ Finset.Ico K' (K' + i), α k) * (c / 2)) := by
        intro i
        induction i with
        | zero => simp
        | succ i ih =>
          have h1 := hvstep (K' + i) (Nat.le_add_right K' i)
          rw [← add_assoc]
          refine h1.trans (max_le (le_max_left _ _) ?_)
          rw [Finset.sum_Ico_succ_top (by omega)]
          rcases le_total (lo j) (v K' - (∑ k ∈ Finset.Ico K' (K' + i), α k) * (c / 2)) with hh | hh
          · rw [max_eq_right hh] at ih
            exact le_max_of_le_right (by nlinarith)
          · rw [max_eq_left hh] at ih
            have : 0 ≤ α (K' + i) * (c / 2) := mul_nonneg (hα _).le (by linarith)
            exact le_max_of_le_left (by linarith)
      obtain ⟨n, hn⟩ := htail K' ((v K' - lo j) / (c / 2))
      have hvle : ∀ k, K' + n ≤ k → v k ≤ lo j := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base =>
          have h := hiter n
          have : v K' - (∑ k ∈ Finset.Ico K' (K' + n), α k) * (c / 2) ≤ lo j := by
            rw [div_lt_iff₀ (by linarith)] at hn; linarith
          rwa [max_eq_left this] at h
        | succ k hk ih =>
          have h := hvstep k (le_trans (Nat.le_add_right K' n) hk)
          have : 0 ≤ α k * (c / 2) := mul_nonneg (hα k).le (by linarith)
          rwa [max_eq_left (by linarith)] at h
      rw [Filter.eventually_atTop]
      refine ⟨K' + n, fun k hk => ?_⟩
      have h := hvle k hk
      have h1 := hsleL k
      have h2 := hK1 K' (le_max_right _ _)
      simp only [hv] at h
      linarith
    have hlbε : ∀ ε > 0, lb j ≤ lo j + ε := fun ε hε =>
      le_of_tendsto (hlimj j) ((hφ.tendsto_atTop.eventually (hsmall ε hε)).mono fun k hk => hk)
    have : lb j ≤ lo j := le_of_forall_pos_le_add fun ε hε => hlbε ε hε
    linarith
  have hdownb : ∀ j, lb j < hi j → Gt j xstar ≤ B j := by
    intro j hj
    by_contra hcon
    push Not at hcon
    set c := Gt j xstar - B j with hcdef
    have hcpos : 0 < c := by simp only [c]; linarith
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
      ((hGconv j).eventually (lt_mem_nhds (show B j + c / 2 < Gt j xstar by
        simp only [c]; linarith)))
    have hinc : ∀ k, K ≤ k → min (hi j) (lam k j + α k * (c / 2)) - a k ≤ lam (k + 1) j := by
      intro k hk
      rw [hstep k j]
      have h1 := hK k hk
      have h2 := (abs_le.mp (hνj k j)).1
      have h3 : α k * (c / 2) - a k ≤ α k * (obs k j - B j) := by
        have : c / 2 - ν k ≤ obs k j - B j := by linarith
        have := mul_le_mul_of_nonneg_left this (hα k).le
        simp only [ha]; linarith
      refine le_min ?_ ?_
      · linarith [min_le_left (hi j) (lam k j + α k * (c / 2)), ha0 k]
      · refine le_trans ?_ (le_max_right _ _)
        linarith [min_le_right (hi j) (lam k j + α k * (c / 2))]
    have hlarge : ∀ ε > 0, ∀ᶠ k in Filter.atTop, hi j - ε ≤ lam k j := by
      intro ε hε
      obtain ⟨K1, hK1⟩ := Filter.eventually_atTop.mp
        (hsL.eventually (lt_mem_nhds (show L - ε < L by linarith)))
      set K' := max K K1 with hK'
      set w : ℕ → ℝ := fun k => lam k j + s k - s K' with hw
      have hwstep : ∀ k, K' ≤ k → min (hi j) (w k + α k * (c / 2)) ≤ w (k + 1) := by
        intro k hk
        have h := hinc k (le_trans (le_max_left _ _) hk)
        have hsk : s (k + 1) = s k + a k := by simp only [hs, Finset.sum_range_succ]
        have hsK : s K' ≤ s k := hsmono hk
        simp only [hw, hsk]
        rcases le_total (hi j) (lam k j + α k * (c / 2)) with hh | hh
        · rw [min_eq_left hh] at h
          exact min_le_of_left_le (by linarith)
        · rw [min_eq_right hh] at h
          exact min_le_of_right_le (by linarith)
      have hiter : ∀ i : ℕ, min (hi j) (w K' + (∑ k ∈ Finset.Ico K' (K' + i), α k) * (c / 2)) ≤
          w (K' + i) := by
        intro i
        induction i with
        | zero => simp
        | succ i ih =>
          have h1 := hwstep (K' + i) (Nat.le_add_right K' i)
          rw [← add_assoc]
          refine le_trans (le_min (min_le_left _ _) ?_) h1
          rw [Finset.sum_Ico_succ_top (by omega)]
          rcases le_total (hi j) (w K' + (∑ k ∈ Finset.Ico K' (K' + i), α k) * (c / 2)) with hh | hh
          · rw [min_eq_left hh] at ih
            have : 0 ≤ α (K' + i) * (c / 2) := mul_nonneg (hα _).le (by linarith)
            exact (min_le_left _ _).trans (by linarith)
          · rw [min_eq_right hh] at ih
            exact min_le_of_right_le (by nlinarith)
      obtain ⟨n, hn⟩ := htail K' ((hi j - w K') / (c / 2))
      have hwge : ∀ k, K' + n ≤ k → hi j ≤ w k := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base =>
          have h := hiter n
          have : hi j ≤ w K' + (∑ k ∈ Finset.Ico K' (K' + n), α k) * (c / 2) := by
            rw [div_lt_iff₀ (by linarith)] at hn; linarith
          rwa [min_eq_left this] at h
        | succ k hk ih =>
          have h := hwstep k (le_trans (Nat.le_add_right K' n) hk)
          have : 0 ≤ α k * (c / 2) := mul_nonneg (hα k).le (by linarith)
          rwa [min_eq_left (by linarith)] at h
      rw [Filter.eventually_atTop]
      refine ⟨K' + n, fun k hk => ?_⟩
      have h := hwge k hk
      have h1 := hsleL k
      have h2 := hK1 K' (le_max_right _ _)
      simp only [hw] at h
      linarith
    have hlbε : ∀ ε > 0, hi j - ε ≤ lb j := fun ε hε =>
      ge_of_tendsto (hlimj j) ((hφ.tendsto_atTop.eventually (hlarge ε hε)).mono fun k hk => hk)
    have : hi j ≤ lb j := le_of_forall_pos_le_add fun ε hε => by linarith [hlbε ε hε]
    linarith
  -- quasi-Fejér with respect to lb: the whole sequence converges
  set D : ℕ → ℝ := fun k => Real.sqrt (∑ j, (lam k j - lb j) ^ 2) with hDdef
  have hD0 : ∀ k, 0 ≤ D k := fun k => Real.sqrt_nonneg _
  have hDsub : Filter.Tendsto (fun k => D (φ k)) Filter.atTop (nhds 0) := by
    have hcont : Continuous (fun l : J → ℝ => Real.sqrt (∑ j, (l j - lb j) ^ 2)) := by fun_prop
    have := (hcont.tendsto lb).comp hlim
    simpa [Function.comp_def] using this
  have hDlim : Filter.Tendsto D Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hDsub) (ε / 2) (by linarith)
    obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp
      (hsL.eventually (lt_mem_nhds (show L - ε / 2 < L by linarith)))
    set m := φ (max N0 N1) with hm
    have hmN1 : N1 ≤ m := le_trans (le_max_right _ _) (hφ.id_le _)
    have h1 := hN0 (max N0 N1) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hD0 _)] at h1
    refine ⟨m, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hD0 _)]
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
    have h2 := hqf lb hlbb hxlbWE hupb hdownb m i
    have h3 := hsleL (m + i)
    have h4 := hN1 m hmN1
    change D (m + i) ≤ D m + (s (m + i) - s m) at h2
    change D m < ε / 2 at h1
    linarith
  have hlamlim : Filter.Tendsto lam Filter.atTop (nhds lb) := by
    rw [tendsto_pi_nhds]
    intro j
    have hsq : ∀ k, |lam k j - lb j| ≤ D k := fun k =>
      Real.abs_le_sqrt (Finset.single_le_sum (f := fun j' => (lam k j' - lb j') ^ 2)
        (fun j' _ => sq_nonneg _) (Finset.mem_univ j))
    have : Filter.Tendsto (fun k => lam k j - lb j) Filter.atTop (nhds 0) :=
      squeeze_zero_norm (fun k => (Real.norm_eq_abs _).le.trans (hsq k)) hDlim
    simpa using this.add_const (lb j)
  exact ⟨lb, hlbb, hxlbWE, hupb, hdownb, hlamlim⟩
