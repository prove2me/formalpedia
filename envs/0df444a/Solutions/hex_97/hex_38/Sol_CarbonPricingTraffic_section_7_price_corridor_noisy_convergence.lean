-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_noisy_convergence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:37:36.877249+00:00
-- url     : https://prove2.me/submissions/ea9e2386-c613-4b96-a9db-7c90bc86877e

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_3f.hex_45.Thm_CarbonPricingTraffic_section_7_price_corridor_equilibrium_exists
import Theorems.hex_24.hex_41.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_price_corridor
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz

namespace MNoisy

theorem sqrt_sum_add_le {J : Type} [Fintype J] (f h : J → ℝ) :
    Real.sqrt (∑ j, (f j + h j) ^ 2) ≤ Real.sqrt (∑ j, f j ^ 2) + Real.sqrt (∑ j, h j ^ 2) := by
  have hF : 0 ≤ ∑ j, f j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hH : 0 ≤ ∑ j, h j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs : (∑ j, f j * h j) ^ 2 ≤ (∑ j, f j ^ 2) * (∑ j, h j ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hfh : ∑ j, f j * h j ≤ Real.sqrt (∑ j, f j ^ 2) * Real.sqrt (∑ j, h j ^ 2) := by
    rw [← Real.sqrt_mul hF]
    exact Real.le_sqrt_of_sq_le hcs
  have hexp : ∑ j, (f j + h j) ^ 2 = ∑ j, f j ^ 2 + 2 * ∑ j, f j * h j + ∑ j, h j ^ 2 := by
    simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Real.sqrt_le_left (by positivity)]
  rw [hexp]
  have h1 := Real.sq_sqrt hF
  have h2 := Real.sq_sqrt hH
  nlinarith

end MNoisy

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j)
    (hlohi : ∀ j, lo j ≤ hi j)
    (α : ℝ) (hα : 0 < α) (hαC : α * ∑ j, ∑ ip, g j ip ^ 2 < 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α * (obs k j - B j))))
    (hnoise : Summable fun k =>
      Real.sqrt (∑ j, (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2)) :
    ∃ lb : J → ℝ, ∃ xb : N.Flow, (∀ j, lo j ≤ lb j ∧ lb j ≤ hi j) ∧
      xb ∈ N.WE τ (Inst.constExt g) lb ∧
      (∀ j, lo j < lb j → B j ≤ Inst.totalExt (Inst.constExt g) j xb) ∧
      (∀ j, lb j < hi j → Inst.totalExt (Inst.constExt g) j xb ≤ B j) ∧
      Filter.Tendsto lam Filter.atTop (nhds lb) ∧
      Filter.Tendsto (fun k => ∑ ip, (xs (lam k) ip - xb ip) ^ 2) Filter.atTop (nhds 0) := by
  set C := ∑ j, ∑ ip, g j ip ^ 2 with hC
  set Gt : J → N.Flow → ℝ := fun j x => Inst.totalExt (Inst.constExt g) j x with hGt
  set c := α * (2 * μ - α * C) with hcdef
  have hc : 0 < c := mul_pos hα (by linarith)
  have hbox : ∀ k j, lo j ≤ lam (k + 1) j ∧ lam (k + 1) j ≤ hi j := by
    intro k j
    rw [hstep k j]
    exact ⟨le_min (hlohi j) (le_max_left _ _), min_le_left _ _⟩
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j; cases k with
    | zero => exact h0 j
    | succ k => exact (hlo j).trans (hbox k j).1
  set ν : ℕ → ℝ := fun k => Real.sqrt (∑ j, (obs k j - Gt j (xs (lam k))) ^ 2) with hν
  have hν0 : ∀ k, 0 ≤ ν k := fun k => Real.sqrt_nonneg _
  have hclamp : ∀ j (a b : ℝ), |min (hi j) (max (lo j) a) - min (hi j) (max (lo j) b)| ≤ |a - b| := by
    intro j a b
    have h1 := abs_max_sub_max_le_abs a b (lo j)
    rw [max_comm a, max_comm b] at h1
    have h2 := abs_min_sub_min_le_max (hi j) (max (lo j) a) (hi j) (max (lo j) b)
    rw [sub_self, abs_zero] at h2
    exact h2.trans (max_le (abs_nonneg _) h1)
  -- noiseless next price
  set nx : ℕ → J → ℝ := fun k j =>
    min (hi j) (max (lo j) (lam k j + α * (Gt j (xs (lam k)) - B j))) with hnx
  -- one-step estimates with respect to any corridor equilibrium
  have qstep : ∀ (l : J → ℝ) (x : N.Flow), x ∈ N.WE τ (Inst.constExt g) l →
      (∀ j, lo j ≤ l j ∧ l j ≤ hi j) →
      (∀ j, lo j < l j → B j ≤ Gt j x) → (∀ j, l j < hi j → Gt j x ≤ B j) → ∀ k,
      ∑ j, (nx k j - l j) ^ 2 ≤ ∑ j, (lam k j - l j) ^ 2 -
        c * ∑ ip, (xs (lam k) ip - x ip) ^ 2 ∧
      Real.sqrt (∑ j, (lam (k + 1) j - l j) ^ 2) ≤
        Real.sqrt (∑ j, (nx k j - l j) ^ 2) + α * ν k := by
    intro l x hx hl hu hd k
    let lam' : ℕ → J → ℝ := fun n => Nat.rec (lam k)
      (fun _ l' j => min (hi j) (max (lo j)
        (l' j + α * (Inst.totalExt (Inst.constExt g) j (xs l') - B j)))) n
    refine ⟨(section_7_multi_pollutant_trial_and_error_price_corridor N τ μ hμ hsm g B α hα xs hxs
      l x hx lo hi hlo hl hu hd lam' (fun j => hnn k j) (fun n j => rfl)).1 0, ?_⟩
    have hsplit : ∑ j, (lam (k + 1) j - l j) ^ 2 =
        ∑ j, ((nx k j - l j) + (lam (k + 1) j - nx k j)) ^ 2 :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    refine (MNoisy.sqrt_sum_add_le _ _).trans (add_le_add_right ?_ _)
    have hterm : ∀ j, (lam (k + 1) j - nx k j) ^ 2 ≤
        (α * (obs k j - Gt j (xs (lam k)))) ^ 2 := by
      intro j
      rw [hstep k j]
      have h := hclamp j (lam k j + α * (obs k j - B j))
        (lam k j + α * (Gt j (xs (lam k)) - B j))
      have heq : lam k j + α * (obs k j - B j) - (lam k j + α * (Gt j (xs (lam k)) - B j)) =
          α * (obs k j - Gt j (xs (lam k))) := by ring
      rw [heq] at h
      calc (min (hi j) (max (lo j) (lam k j + α * (obs k j - B j))) - nx k j) ^ 2
          = |min (hi j) (max (lo j) (lam k j + α * (obs k j - B j))) - nx k j| ^ 2 :=
            (sq_abs _).symm
        _ ≤ |α * (obs k j - Gt j (xs (lam k)))| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
        _ = _ := sq_abs _
    calc Real.sqrt (∑ j, (lam (k + 1) j - nx k j) ^ 2)
        ≤ Real.sqrt (∑ j, (α * (obs k j - Gt j (xs (lam k)))) ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => hterm j)
      _ = α * ν k := by
          simp only [hν, mul_pow, ← Finset.mul_sum]
          rw [Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le]
  have qf : ∀ (l : J → ℝ) (x : N.Flow), x ∈ N.WE τ (Inst.constExt g) l →
      (∀ j, lo j ≤ l j ∧ l j ≤ hi j) →
      (∀ j, lo j < l j → B j ≤ Gt j x) → (∀ j, l j < hi j → Gt j x ≤ B j) → ∀ k,
      Real.sqrt (∑ j, (lam (k + 1) j - l j) ^ 2) ≤
        Real.sqrt (∑ j, (lam k j - l j) ^ 2) + α * ν k := by
    intro l x hx hl hu hd k
    obtain ⟨h1, h2⟩ := qstep l x hx hl hu hd k
    have : Real.sqrt (∑ j, (nx k j - l j) ^ 2) ≤ Real.sqrt (∑ j, (lam k j - l j) ^ 2) :=
      Real.sqrt_le_sqrt (by
        have := mul_nonneg hc.le (Finset.sum_nonneg fun ip (_ : ip ∈ Finset.univ) =>
          sq_nonneg (xs (lam k) ip - x ip))
        linarith)
    linarith
  -- reference corridor equilibrium
  obtain ⟨ls, hlsb, xstar, hxstar, hup, hdown⟩ :=
    section_7_price_corridor_equilibrium_exists N τ hτ g B lo hi hlo hlohi
  set E : ℕ → ℝ := fun k => ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 with hEdef
  have hE0 : ∀ k, 0 ≤ E k := fun k => Finset.sum_nonneg fun ip _ => sq_nonneg _
  set D : ℕ → ℝ := fun k => ∑ j, (lam k j - ls j) ^ 2 with hD
  have hD0 : ∀ k, 0 ≤ D k := fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
  set S := ∑' k, ν k with hS
  have hpartS : ∀ n, ∑ k ∈ Finset.range n, ν k ≤ S := fun n =>
    hnoise.sum_le_tsum _ (fun k _ => hν0 k)
  have hνS : ∀ k, ν k ≤ S := fun k => hnoise.le_tsum k (fun j _ => hν0 j)
  have hS0 : 0 ≤ S := tsum_nonneg hν0
  have hbound : ∀ n, Real.sqrt (D n) ≤ Real.sqrt (D 0) + α * ∑ k ∈ Finset.range n, ν k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := qf ls xstar hxstar hlsb hup hdown n
      rw [Finset.sum_range_succ, mul_add]
      change Real.sqrt (D (n + 1)) ≤ Real.sqrt (D n) + α * ν n at this
      linarith
  set R := Real.sqrt (D 0) + α * S with hR
  have hRD : ∀ n, Real.sqrt (D n) ≤ R := fun n =>
    (hbound n).trans (by have := mul_le_mul_of_nonneg_left (hpartS n) hα.le; linarith)
  have hstepD : ∀ k, D (k + 1) ≤ D k - c * E k + (2 * α * R + α ^ 2 * S) * ν k := by
    intro k
    obtain ⟨hA, h1⟩ := qstep ls xstar hxstar hlsb hup hdown k
    set A := ∑ j, (nx k j - ls j) ^ 2
    have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsA : Real.sqrt A ≤ R :=
      (Real.sqrt_le_sqrt (by linarith [mul_nonneg hc.le (hE0 k)])).trans (hRD k)
    have hsq : D (k + 1) ≤ (Real.sqrt A + α * ν k) ^ 2 := by
      have := Real.sq_sqrt (hD0 (k + 1))
      have hs0 := Real.sqrt_nonneg (D (k + 1))
      change Real.sqrt (D (k + 1)) ≤ Real.sqrt A + α * ν k at h1
      nlinarith
    have hAeq := Real.sq_sqrt hA0
    have hsA0 := Real.sqrt_nonneg A
    have e1 : 2 * (Real.sqrt A) * (α * ν k) ≤ 2 * R * (α * ν k) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hα.le (hν0 k))
    have e2 : (α * ν k) ^ 2 ≤ α ^ 2 * S * ν k := by
      have := mul_le_mul_of_nonneg_left (hνS k) (mul_nonneg (sq_nonneg α) (hν0 k))
      nlinarith
    change A ≤ D k - c * E k at hA
    nlinarith
  set W := 2 * α * R + α ^ 2 * S with hW
  have hW0 : 0 ≤ W := by
    have : 0 ≤ R := le_trans (Real.sqrt_nonneg _) (hRD 0)
    positivity
  have hpart : ∀ n, c * ∑ k ∈ Finset.range n, E k ≤ D 0 - D n + W * ∑ k ∈ Finset.range n, ν k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add]
      have := hstepD n
      linarith
  have hsumE : Summable E := by
    apply summable_of_sum_range_le hE0 (c := (D 0 + W * S) / c)
    intro n
    rw [le_div_iff₀ hc]
    have h1 := hpart n
    have h2 := mul_le_mul_of_nonneg_left (hpartS n) hW0
    linarith [hD0 n]
  have hE : Filter.Tendsto E Filter.atTop (nhds 0) := hsumE.tendsto_atTop_zero
  -- bounded prices and a cluster point
  have hball : ∀ k, lam k ∈ Metric.closedBall ls R := by
    intro k
    have hR0 : 0 ≤ R := le_trans (Real.sqrt_nonneg _) (hRD 0)
    rw [Metric.mem_closedBall, dist_pi_le_iff hR0]
    intro j
    rw [Real.dist_eq]
    have h1 : |lam k j - ls j| ≤ Real.sqrt (D k) :=
      Real.abs_le_sqrt (Finset.single_le_sum (f := fun j' => (lam k j' - ls j') ^ 2)
        (fun j' _ => sq_nonneg _) (Finset.mem_univ j))
    linarith [hRD k]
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
  -- corridor conditions at the cluster point
  have hupb : ∀ j, lo j < lb j → B j ≤ Gt j xstar := by
    intro j hj
    by_contra hcon
    push Not at hcon
    set c := B j - Gt j xstar with hcdef
    have hcpos : 0 < c := by simp only [c]; linarith
    set d := α * (c / 2)
    have hd : 0 < d := mul_pos hα (by linarith)
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
      ((hObs j).eventually (gt_mem_nhds (show Gt j xstar < B j - c / 2 by
        simp only [c]; linarith)))
    have hdec : ∀ k, K ≤ k → lam (k + 1) j ≤ max (lo j) (lam k j - d) := by
      intro k hk
      rw [hstep k j]
      refine (min_le_right _ _).trans (max_le_max le_rfl ?_)
      have := hK k hk
      have : α * (obs k j - B j) ≤ α * (-(c / 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) hα.le
      show lam k j + α * (obs k j - B j) ≤ lam k j - d
      simp only [d]; linarith
    have hiter : ∀ i : ℕ, lam (K + i) j ≤ max (lo j) (lam K j - i * d) := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        have h1 := hdec (K + i) (Nat.le_add_right K i)
        rw [← add_assoc]
        refine h1.trans (max_le (le_max_left _ _) ?_)
        rcases le_total (lo j) (lam K j - i * d) with ha | ha
        · rw [max_eq_right ha] at ih
          push_cast
          exact le_max_of_le_right (by linarith)
        · rw [max_eq_left ha] at ih
          exact le_max_of_le_left (by linarith)
    obtain ⟨n, hn⟩ := exists_nat_gt ((lam K j - lo j) / d)
    have hzero : ∀ k, K + n + 1 ≤ k → lam k j = lo j := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        have h := hdec (K + n) (Nat.le_add_right K n)
        have h2 := hiter n
        have : lam K j - n * d ≤ lo j := by
          rw [div_lt_iff₀ hd] at hn; linarith
        rw [max_eq_left this] at h2
        have h3 : lam (K + n) j - d ≤ lo j := by linarith
        rw [max_eq_left h3] at h
        exact le_antisymm h (hbox (K + n) j).1
      | succ k hk ih =>
        obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        have h := hdec k (by omega)
        rw [ih] at h
        rw [max_eq_left (by linarith)] at h
        exact le_antisymm h (hbox k j).1
    have hev : ∀ᶠ k in Filter.atTop, lam (φ k) j = lo j := by
      rw [Filter.eventually_atTop]
      exact ⟨K + n + 1, fun k hk => hzero (φ k) (le_trans hk (hφ.id_le k))⟩
    have hlb : lb j = lo j :=
      tendsto_nhds_unique (hlimj j) (tendsto_const_nhds.congr' (hev.mono fun k hk => hk.symm))
    linarith
  have hdownb : ∀ j, lb j < hi j → Gt j xstar ≤ B j := by
    intro j hj
    by_contra hcon
    push Not at hcon
    set c := Gt j xstar - B j with hcdef
    have hcpos : 0 < c := by simp only [c]; linarith
    set d := α * (c / 2)
    have hd : 0 < d := mul_pos hα (by linarith)
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
      ((hObs j).eventually (lt_mem_nhds (show B j + c / 2 < Gt j xstar by
        simp only [c]; linarith)))
    have hinc : ∀ k, K ≤ k → min (hi j) (lam k j + d) ≤ lam (k + 1) j := by
      intro k hk
      rw [hstep k j]
      refine min_le_min le_rfl (le_trans ?_ (le_max_right _ _))
      have := hK k hk
      have : α * (c / 2) ≤ α * (obs k j - B j) :=
        mul_le_mul_of_nonneg_left (by linarith) hα.le
      show lam k j + d ≤ lam k j + α * (obs k j - B j)
      simp only [d]; linarith
    have hiter : ∀ i : ℕ, min (hi j) (lam K j + i * d) ≤ lam (K + i) j := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        have h1 := hinc (K + i) (Nat.le_add_right K i)
        rw [← add_assoc]
        refine le_trans (le_min (min_le_left _ _) ?_) h1
        rcases le_total (hi j) (lam K j + i * d) with ha | ha
        · rw [min_eq_left ha] at ih
          exact (min_le_left _ _).trans (by linarith)
        · rw [min_eq_right ha] at ih
          push_cast
          exact min_le_of_right_le (by linarith)
    obtain ⟨n, hn⟩ := exists_nat_gt ((hi j - lam K j) / d)
    have htop : ∀ k, K + n + 1 ≤ k → lam k j = hi j := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        have h := hinc (K + n) (Nat.le_add_right K n)
        have h2 := hiter n
        have : hi j ≤ lam K j + n * d := by
          rw [div_lt_iff₀ hd] at hn; linarith
        rw [min_eq_left this] at h2
        have h3 : hi j ≤ lam (K + n) j + d := by linarith
        rw [min_eq_left h3] at h
        exact le_antisymm (hbox (K + n) j).2 h
      | succ k hk ih =>
        have h := hinc k (by omega)
        rw [ih] at h
        rw [min_eq_left (by linarith)] at h
        exact le_antisymm (hbox k j).2 h
    have hev : ∀ᶠ k in Filter.atTop, lam (φ k) j = hi j := by
      rw [Filter.eventually_atTop]
      exact ⟨K + n + 1, fun k hk => htop (φ k) (le_trans hk (hφ.id_le k))⟩
    have hlb : lb j = hi j :=
      tendsto_nhds_unique (hlimj j) (tendsto_const_nhds.congr' (hev.mono fun k hk => hk.symm))
    linarith
  -- quasi-Fejér with respect to lb: the whole sequence converges
  set a : ℕ → ℝ := fun k => Real.sqrt (∑ j, (lam k j - lb j) ^ 2) with hadef
  have ha0 : ∀ k, 0 ≤ a k := fun k => Real.sqrt_nonneg _
  have hstepa : ∀ k, a (k + 1) ≤ a k + α * ν k := qf lb xstar hxlbWE hlbb hupb hdownb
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
  exact ⟨lb, xstar, hlbb, hxlbWE, hupb, hdownb, hlamlim, hE⟩
