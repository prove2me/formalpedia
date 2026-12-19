-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_noisy_separate_steps_variable_step_vanishing_noise
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:33:21.457995+00:00
-- url     : https://prove2.me/submissions/33029e4d-dcd0-4e5c-9979-677e0ac3a7a1

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_37.hex_8a.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_separate_steps_variable_step_error_bound

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (κ : ℝ) (hκ0 : 0 < κ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2 / w j))
    (η : ℕ → ℝ) (hη : ∀ k, 0 < η k) (hηκ : ∀ k, η k * κ ≤ 1)
    (hηC : ∀ k, η k * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + η k * w j * (obs k j - B j))))
    (hdiv : Filter.Tendsto (fun n => ∑ k ∈ Finset.range n, η k) Filter.atTop Filter.atTop)
    (hnoise : Filter.Tendsto (fun k => Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto lam Filter.atTop (nhds ls) := by
  have hone := (section_7_price_corridor_noisy_separate_steps_variable_step_error_bound N τ μ hμ hsm g B w hw xs hxs ls xstar hxstar lo hi hlo hlsb hup hdown κ hκ η hη hηκ hηC lam h0 obs hstep).1
  set s : ℕ → ℝ := fun n => Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) with hs
  set e : ℕ → ℝ := fun k => Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) with he
  set A : ℕ → ℝ := fun n => ∑ k ∈ Finset.range n, η k with hA
  have hs0 : ∀ n, 0 ≤ s n := fun n => Real.sqrt_nonneg _
  have hqle : ∀ k, Real.sqrt (1 - η k * κ) ≤ 1 - η k * κ / 2 := by
    intro k
    have h1 := hηκ k
    have h2 : 0 < η k * κ := mul_pos (hη k) hκ0
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hd : Filter.Tendsto s Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hV : 0 < ε * κ / 4 := by positivity
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hnoise.eventually (gt_mem_nhds hV))
    set u : ℕ → ℝ := fun n => max (s n - ε / 2) 0 with hu
    have hstep' : ∀ k, K ≤ k → u (k + 1) ≤ (1 - η k * κ / 2) * u k := by
      intro k hk
      have h1 := hone k
      have h2 := hK k hk
      have h3 := hqle k
      have hc0 : 0 ≤ 1 - η k * κ / 2 := by nlinarith [hηκ k, mul_pos (hη k) hκ0]
      have h4 : Real.sqrt (1 - η k * κ) * s k ≤ (1 - η k * κ / 2) * s k :=
        mul_le_mul_of_nonneg_right h3 (hs0 k)
      have h5 : η k * e k ≤ η k * (ε * κ / 4) := mul_le_mul_of_nonneg_left h2.le (hη k).le
      have h6 : s (k + 1) - ε / 2 ≤ (1 - η k * κ / 2) * (s k - ε / 2) := by
        change s (k + 1) ≤ _ + η k * e k at h1
        nlinarith
      have h7 : (1 - η k * κ / 2) * (s k - ε / 2) ≤ (1 - η k * κ / 2) * u k :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) hc0
      have h8 : 0 ≤ (1 - η k * κ / 2) * u k := mul_nonneg hc0 (le_max_right _ _)
      exact max_le (h6.trans h7) h8
    have hind : ∀ n, K ≤ n → u n ≤ Real.exp (-(κ / 2 * (A n - A K))) * u K := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ n hn ih =>
        have h1 := hstep' n hn
        have hc : 1 - η n * κ / 2 ≤ Real.exp (-(κ / 2 * η n)) := by
          have := Real.add_one_le_exp (-(κ / 2 * η n))
          linarith
        have hc0 : 0 ≤ 1 - η n * κ / 2 := by nlinarith [hηκ n, mul_pos (hη n) hκ0]
        have hu0 : 0 ≤ u n := le_max_right _ _
        have hA1 : A (n + 1) = A n + η n := Finset.sum_range_succ _ _
        calc u (n + 1) ≤ (1 - η n * κ / 2) * u n := h1
          _ ≤ Real.exp (-(κ / 2 * η n)) * (Real.exp (-(κ / 2 * (A n - A K))) * u K) :=
            mul_le_mul hc ih hu0 (Real.exp_pos _).le
          _ = Real.exp (-(κ / 2 * (A (n + 1) - A K))) * u K := by
            rw [← mul_assoc, ← Real.exp_add, hA1]
            congr 2
            ring
    have hexp : Filter.Tendsto (fun n => Real.exp (κ / 2 * A K) * u K * Real.exp (-(κ / 2 * A n)))
        Filter.atTop (nhds 0) := by
      have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (hdiv.const_mul_atTop (half_pos hκ0))).const_mul (Real.exp (κ / 2 * A K) * u K)
      rw [mul_zero] at h1
      exact h1
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hexp.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨max K M, fun n hn => ?_⟩
    have h1 := hind n (le_of_max_le_left hn)
    have h2 := hM n (le_of_max_le_right hn)
    have h3 : Real.exp (-(κ / 2 * (A n - A K))) * u K =
        Real.exp (κ / 2 * A K) * u K * Real.exp (-(κ / 2 * A n)) := by
      rw [mul_comm (Real.exp (κ / 2 * A K)) (u K), mul_assoc, ← Real.exp_add]
      rw [mul_comm]
      congr 2
      ring
    have h4 : s n - ε / 2 ≤ u n := le_max_left _ _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hs0 n)]
    linarith
  refine ⟨hd, ?_⟩
  have hsq0 : ∀ a : ℕ → ℝ, Filter.Tendsto (fun k => a k ^ 2) Filter.atTop (nhds 0) →
      Filter.Tendsto a Filter.atTop (nhds 0) := by
    intro a h1
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    simp only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h2
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.norm_eq_abs] using h2
  have hd2 : Filter.Tendsto (fun n => ∑ j, (lam n j - ls j) ^ 2 / w j) Filter.atTop (nhds 0) := by
    have := hd.pow 2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
    refine this.congr fun n => ?_
    rw [hs, Real.sq_sqrt (Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hw j).le)]
  rw [tendsto_pi_nhds]
  intro j
  have h1 : Filter.Tendsto (fun n => (lam n j - ls j) ^ 2 / w j) Filter.atTop (nhds 0) :=
    squeeze_zero (fun n => div_nonneg (sq_nonneg _) (hw j).le)
      (fun n => Finset.single_le_sum (f := fun i => (lam n i - ls i) ^ 2 / w i)
        (fun i _ => div_nonneg (sq_nonneg _) (hw i).le) (Finset.mem_univ j)) hd2
  have h2 : Filter.Tendsto (fun n => (lam n j - ls j) ^ 2) Filter.atTop (nhds 0) := by
    have := h1.const_mul (w j)
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    field_simp [(hw j).ne']
  have h3 := hsq0 _ h2
  rw [tendsto_zero_iff_norm_tendsto_zero] at h3
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact h3
