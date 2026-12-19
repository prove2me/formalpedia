-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_separate_steps_noisy_delayed_measurement
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:04:26.931842+00:00
-- url     : https://prove2.me/submissions/84f84a28-1141-476b-b2b6-e107d683f8c9

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_5b.hex_f2.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_separate_steps_time_varying_error_bound
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz

namespace MNDelayC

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

end MNDelayC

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
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2 / w j))
    (α : ℝ) (hα : 0 < α) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (d : ℕ) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j)
      (lam k j + α * w j * (obs k j - B j))))
    (V : ℝ) (hV : ∀ k, Real.sqrt (∑ j, w j *
      (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam (k - d)))) ^ 2) ≤ V)
    (q β : ℝ) (hq : q = Real.sqrt (1 - α * κ))
    (hβ : β = α * (∑ j, w j * ∑ ip, g j ip ^ 2) / μ) (hlt : q + 2 * β < 1) :
    (∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → (q + β) * ρ ^ d + β ≤ ρ ^ (d + 1) →
      ∀ n, Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) ≤
        ρ ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) + α * V / (1 - q - 2 * β)) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop,
      Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) ≤ α * V / (1 - q - 2 * β) + ε := by
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k =>
      rw [hstep k j]
      exact le_min ((hlo j).trans ((hlsb j).1.trans (hlsb j).2)) ((hlo j).trans (le_max_left _ _))
  obtain ⟨hone, -⟩ :=
    section_7_price_corridor_noisy_separate_steps_time_varying_error_bound N τ μ hμ
      hsm g B w hw xs hxs ls xstar hxstar lo hi hlo hlsb hup hdown κ hκ α hα hακ hαC lam h0
      obs hstep
  set Cw := ∑ j, w j * ∑ ip, g j ip ^ 2 with hCw
  have hCw0 : 0 ≤ Cw := Finset.sum_nonneg fun j _ => mul_nonneg (hw j).le
    (Finset.sum_nonneg fun ip _ => sq_nonneg _)
  set s : ℕ → ℝ := fun n => Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) with hs
  have hs0 : ∀ n, 0 ≤ s n := fun n => Real.sqrt_nonneg _
  -- emissions are Lipschitz in the flow
  have hG : ∀ x y : N.Flow,
      Real.sqrt (∑ j, w j * (Inst.totalExt (Inst.constExt g) j x -
        Inst.totalExt (Inst.constExt g) j y) ^ 2) ≤
        Real.sqrt Cw * Real.sqrt (∑ ip, (x ip - y ip) ^ 2) := by
    intro x y
    rw [← Real.sqrt_mul hCw0]
    apply Real.sqrt_le_sqrt
    have hdiff : ∀ j, Inst.totalExt (Inst.constExt g) j x - Inst.totalExt (Inst.constExt g) j y =
        ∑ ip, g j ip * (x ip - y ip) := by
      intro j
      simp only [Inst.totalExt, Inst.constExt, ← Finset.sum_sub_distrib, mul_sub]
    calc ∑ j, w j * (Inst.totalExt (Inst.constExt g) j x - Inst.totalExt (Inst.constExt g) j y) ^ 2
        ≤ ∑ j, w j * ((∑ ip, g j ip ^ 2) * ∑ ip, (x ip - y ip) ^ 2) := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw j).le
          rw [hdiff j]
          exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = Cw * ∑ ip, (x ip - y ip) ^ 2 := by
          rw [hCw, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
  -- equilibrium flows are Lipschitz in the price
  have hX : ∀ l l' : J → ℝ, (∀ j, 0 ≤ l j) → (∀ j, 0 ≤ l' j) →
      μ * Real.sqrt (∑ ip, (xs l ip - xs l' ip) ^ 2) ≤
        Real.sqrt Cw * Real.sqrt (∑ j, (l j - l' j) ^ 2 / w j) := by
    intro l l' hl hl'
    have hL := (lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g l' l (xs l') (xs l)
      (hxs l' hl') (hxs l hl)).2
    have hcs' : ∀ ip, (∑ j, (l j - l' j) * g j ip) ^ 2 ≤
        (∑ j, (l j - l' j) ^ 2 / w j) * (∑ j, w j * g j ip ^ 2) := by
      intro ip
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j => (l j - l' j) / Real.sqrt (w j)) (fun j => Real.sqrt (w j) * g j ip)
      have e1 : ∀ j, (l j - l' j) / Real.sqrt (w j) * (Real.sqrt (w j) * g j ip) =
          (l j - l' j) * g j ip := fun j => by
        have := Real.sqrt_pos.mpr (hw j)
        field_simp
      have e2 : ∀ j, ((l j - l' j) / Real.sqrt (w j)) ^ 2 = (l j - l' j) ^ 2 / w j :=
        fun j => by rw [div_pow, Real.sq_sqrt (hw j).le]
      have e3 : ∀ j, (Real.sqrt (w j) * g j ip) ^ 2 = w j * g j ip ^ 2 :=
        fun j => by rw [mul_pow, Real.sq_sqrt (hw j).le]
      simp only [e1, e2, e3] at h
      exact h
    have hsumip : ∑ ip, (∑ j, (l j - l' j) * g j ip) ^ 2 ≤ (∑ j, (l j - l' j) ^ 2 / w j) * Cw := by
      calc ∑ ip, (∑ j, (l j - l' j) * g j ip) ^ 2
          ≤ ∑ ip, (∑ j, (l j - l' j) ^ 2 / w j) * (∑ j, w j * g j ip ^ 2) :=
            Finset.sum_le_sum fun ip _ => hcs' ip
        _ = (∑ j, (l j - l' j) ^ 2 / w j) * Cw := by
            rw [← Finset.mul_sum, hCw, Finset.sum_comm]
            congr 1
            exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    rw [← Real.sqrt_mul hCw0, mul_comm Cw]
    rw [show μ * Real.sqrt (∑ ip, (xs l ip - xs l' ip) ^ 2) =
        Real.sqrt (μ ^ 2 * ∑ ip, (xs l ip - xs l' ip) ^ 2) by
      rw [Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ.le]]
    exact Real.sqrt_le_sqrt (hL.trans hsumip)
  -- triangle inequality for the weighted price norm
  have htri : ∀ a b, Real.sqrt (∑ j, (lam a j - lam b j) ^ 2 / w j) ≤ s a + s b := by
    intro a b
    have hws : ∀ j (a : ℝ), a ^ 2 / w j = (a / Real.sqrt (w j)) ^ 2 := fun j a => by
      rw [div_pow, Real.sq_sqrt (hw j).le]
    have h := MNDelayC.sqrt_sum_add_le (fun j => (lam a j - ls j) / Real.sqrt (w j))
      (fun j => (ls j - lam b j) / Real.sqrt (w j))
    have e1 : ∑ j, ((lam a j - ls j) / Real.sqrt (w j) + (ls j - lam b j) / Real.sqrt (w j)) ^ 2 =
        ∑ j, (lam a j - lam b j) ^ 2 / w j :=
      Finset.sum_congr rfl fun j _ => by rw [hws j, ← add_div]; ring_nf
    have e2 : ∑ j, ((ls j - lam b j) / Real.sqrt (w j)) ^ 2 =
        ∑ j, (lam b j - ls j) ^ 2 / w j :=
      Finset.sum_congr rfl fun j _ => by rw [← hws j]; ring_nf
    have e3 : ∑ j, ((lam a j - ls j) / Real.sqrt (w j)) ^ 2 = ∑ j, (lam a j - ls j) ^ 2 / w j :=
      Finset.sum_congr rfl fun j _ => by rw [← hws j]
    rw [e1, e2, e3] at h
    exact h
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have hq0 : 0 ≤ q := by rw [hq]; exact Real.sqrt_nonneg _
  -- the delayed error
  have hdel : ∀ a b, α * Real.sqrt (∑ j, w j * (Inst.totalExt (Inst.constExt g) j (xs (lam a)) -
      Inst.totalExt (Inst.constExt g) j (xs (lam b))) ^ 2) ≤ β * (s a + s b) := by
    intro a b
    have h1 := hG (xs (lam a)) (xs (lam b))
    have h2 := hX (lam a) (lam b) (hnn a) (hnn b)
    have h3 := htri a b
    have hsq : Real.sqrt Cw * Real.sqrt Cw = Cw := Real.mul_self_sqrt hCw0
    have h4 : μ * Real.sqrt (∑ j, w j * (Inst.totalExt (Inst.constExt g) j (xs (lam a)) -
        Inst.totalExt (Inst.constExt g) j (xs (lam b))) ^ 2) ≤ Cw * (s a + s b) := by
      calc μ * Real.sqrt (∑ j, w j * (Inst.totalExt (Inst.constExt g) j (xs (lam a)) -
            Inst.totalExt (Inst.constExt g) j (xs (lam b))) ^ 2)
          ≤ μ * (Real.sqrt Cw * Real.sqrt (∑ ip, (xs (lam a) ip - xs (lam b) ip) ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 hμ.le
        _ = Real.sqrt Cw * (μ * Real.sqrt (∑ ip, (xs (lam a) ip - xs (lam b) ip) ^ 2)) := by
            ring
        _ ≤ Real.sqrt Cw * (Real.sqrt Cw *
              Real.sqrt (∑ j, (lam a j - lam b j) ^ 2 / w j)) :=
            mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt Cw * (Real.sqrt Cw * (s a + s b)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _))
              (Real.sqrt_nonneg _)
        _ = Cw * (s a + s b) := by rw [← mul_assoc, hsq]
    rw [hβ, div_mul_eq_mul_div, le_div_iff₀ hμ]
    nlinarith
  -- recursion
  have hV0 : 0 ≤ V := le_trans (Real.sqrt_nonneg _) (hV 0)
  have hrec : ∀ k, s (k + 1) ≤ (q + β) * s k + β * s (k - d) + α * V := by
    intro k
    have h := hone k
    have hd := hdel (k - d) k
    rw [← hq] at h
    change s (k + 1) ≤ q * s k + _ at h
    have htr := MNDelayC.sqrt_sum_add_le (fun j => Real.sqrt (w j) *
        (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam (k - d)))))
      (fun j => Real.sqrt (w j) * (Inst.totalExt (Inst.constExt g) j (xs (lam (k - d))) -
        Inst.totalExt (Inst.constExt g) j (xs (lam k))))
    have e1 : ∀ (j : J) (a : ℝ), (Real.sqrt (w j) * a) ^ 2 = w j * a ^ 2 := fun j a => by
      rw [mul_pow, Real.sq_sqrt (hw j).le]
    have e2 : ∀ j, Real.sqrt (w j) * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam (k - d)))) +
        Real.sqrt (w j) * (Inst.totalExt (Inst.constExt g) j (xs (lam (k - d))) -
          Inst.totalExt (Inst.constExt g) j (xs (lam k))) =
        Real.sqrt (w j) * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) := fun j => by ring
    simp only [e2, e1] at htr
    have h2 := mul_le_mul_of_nonneg_left htr hα.le
    have h3 := mul_le_mul_of_nonneg_left (hV k) hα.le
    nlinarith
  have hgap : 0 < 1 - q - 2 * β := by linarith
  set Cc := α * V / (1 - q - 2 * β) with hCc
  have hCc0 : 0 ≤ Cc := div_nonneg (mul_nonneg hα.le hV0) hgap.le
  have hCcfix : (q + 2 * β) * Cc + α * V = Cc := by
    rw [hCc]; field_simp; ring
  have hbound : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → (q + β) * ρ ^ d + β ≤ ρ ^ (d + 1) →
      ∀ n, s n ≤ ρ ^ n * s 0 + Cc := by
    intro ρ hρ0 hρ1 hρd n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      cases n with
      | zero => simp [hCc0]
      | succ k =>
        have h1 := hrec k
        have hk := ih k (by omega)
        have hkd := ih (k - d) (by omega)
        have hqb : 0 ≤ q + β := by linarith
        have hS0 := hs0 0
        have h2 : (q + β) * s k + β * s (k - d) ≤
            ((q + β) * ρ ^ k + β * ρ ^ (k - d)) * s 0 + (q + 2 * β) * Cc := by
          nlinarith [mul_le_mul_of_nonneg_left hk hqb, mul_le_mul_of_nonneg_left hkd hβ0]
        have h3 : (q + β) * ρ ^ k + β * ρ ^ (k - d) ≤ ρ ^ (k + 1) := by
          rcases le_or_gt d k with hdk | hdk
          · obtain ⟨m, hm⟩ : ∃ m, k = d + m := ⟨k - d, by omega⟩
            have hkm : k - d = m := by omega
            rw [hkm, hm]
            have hp : 0 ≤ ρ ^ m := pow_nonneg hρ0.le _
            have h5 := mul_le_mul_of_nonneg_left hρd hp
            have e1 : (q + β) * ρ ^ (d + m) + β * ρ ^ m = ρ ^ m * ((q + β) * ρ ^ d + β) := by ring
            have e2 : ρ ^ (d + m + 1) = ρ ^ m * ρ ^ (d + 1) := by ring
            rw [e1, e2]
            exact h5
          · have hz : k - d = 0 := by omega
            rw [hz, pow_zero, mul_one]
            obtain ⟨m, hm⟩ : ∃ m, d = k + m + 1 := ⟨d - (k + 1), by omega⟩
            have hP0 : 0 < ρ ^ (m + 1) := pow_pos hρ0 _
            have hP1 : ρ ^ (m + 1) ≤ 1 := pow_le_one₀ hρ0.le hρ1
            have e1 : ρ ^ d = ρ ^ k * ρ ^ (m + 1) := by rw [hm]; ring
            have e2 : ρ ^ (d + 1) = ρ ^ (k + 1) * ρ ^ (m + 1) := by rw [hm]; ring
            have hr := hρd
            rw [e1, e2] at hr
            have h7 : β ≤ ρ ^ (m + 1) * (ρ ^ (k + 1) - (q + β) * ρ ^ k) := by
              have e : ρ ^ (m + 1) * (ρ ^ (k + 1) - (q + β) * ρ ^ k) =
                  ρ ^ (k + 1) * ρ ^ (m + 1) - (q + β) * (ρ ^ k * ρ ^ (m + 1)) := by ring
              rw [e]; linarith
            have hXP : 0 ≤ ρ ^ (m + 1) * (ρ ^ (k + 1) - (q + β) * ρ ^ k) := le_trans hβ0 h7
            have hX : 0 ≤ ρ ^ (k + 1) - (q + β) * ρ ^ k := (mul_nonneg_iff_of_pos_left hP0).mp hXP
            have h6 : ρ ^ (m + 1) * (ρ ^ (k + 1) - (q + β) * ρ ^ k) ≤ ρ ^ (k + 1) - (q + β) * ρ ^ k := by
              have := mul_le_mul_of_nonneg_right hP1 hX
              linarith
            linarith
        have h4 := mul_le_mul_of_nonneg_right h3 hS0
        linarith
  refine ⟨hbound, fun ε hε => ?_⟩
  -- existence of a rate below one
  have hex : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ (q + β) * ρ ^ d + β ≤ ρ ^ (d + 1) := by
    have hc : Continuous (fun t : ℝ => t ^ (d + 1) - (q + β) * t ^ d - β) := by fun_prop
    have h1 : 0 < (fun t : ℝ => t ^ (d + 1) - (q + β) * t ^ d - β) 1 := by
      simp only [one_pow, mul_one]; linarith
    have hev := hc.continuousAt.eventually (lt_mem_nhds h1)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨max (1 / 2) (1 - δ / 2), by positivity, max_lt (by norm_num) (by linarith), ?_⟩
    have hd' : dist (max (1 / 2) (1 - δ / 2)) 1 < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor
      · have := le_max_right (1 / 2 : ℝ) (1 - δ / 2); linarith
      · have := max_lt (show (1 / 2 : ℝ) < 1 by norm_num) (show 1 - δ / 2 < 1 by linarith)
        linarith
    have := hball hd'
    linarith
  obtain ⟨ρ, hρ0, hρ1, hρd⟩ := hex
  have hA : Filter.Tendsto (fun n : ℕ => ρ ^ n * s 0) Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).mul_const (s 0)
    simpa using this
  filter_upwards [hA.eventually (gt_mem_nhds hε)] with n hn
  have := hbound ρ hρ0 hρ1.le hρd n
  linarith
