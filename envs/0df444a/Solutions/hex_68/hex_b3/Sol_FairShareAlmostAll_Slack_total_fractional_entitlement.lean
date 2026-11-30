-- Prove2me | solution 1 for FairShareAlmostAll.Slack.total_fractional_entitlement
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:49:43.898445+00:00
-- url     : https://prove2.me/submissions/5d9cfbeb-9e75-44a6-a491-5b1f92d2d924

import Mathlib
import Theorems.hex_33.hex_13.Thm_FairShareAlmostAll_Slack_count_fractional_agents

open FairShareAlmostAll.Slack MeasureTheory Set

namespace FSAA_TOTAL

lemma indicator_integral (b c : ℝ) (hb : 0 < b) (hbc : b ≤ c) :
    ∫ z in Ioc 0 c, (Iic b).indicator (fun _ => (1 : ℝ)) z = b := by
  rw [setIntegral_indicator measurableSet_Iic]
  have : Ioc 0 c ∩ Iic b = Ioc 0 b := by
    ext z; simp only [mem_inter_iff, mem_Ioc, mem_Iic]; constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, le_trans h2 hbc⟩, h2⟩
  rw [this, setIntegral_const, Real.volume_real_Ioc_of_le hb.le]
  simp

lemma log_integral (q c : ℝ) (hc : 0 < c) :
    ∫ z in Ioc 0 c, (2 + 2 * q * Real.log (1 / z)) = 2 * c + 2 * q * c * (Real.log (1 / c) + 1) := by
  rw [← intervalIntegral.integral_of_le hc.le]
  have hfun : (fun z : ℝ => 2 + 2 * q * Real.log (1 / z)) = fun z => 2 + (2 * q) * (- Real.log z) := by
    funext z; rw [one_div, Real.log_inv]
  have hi : IntervalIntegrable (fun z : ℝ => (2 * q) * -Real.log z) volume 0 c :=
    (intervalIntegral.intervalIntegrable_log'.neg).const_mul (2 * q)
  rw [hfun, intervalIntegral.integral_add intervalIntegrable_const hi,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_neg, integral_log]
  rw [one_div, Real.log_inv]
  simp
  ring

lemma numerics (q : ℕ) (hq : 16 ≤ q) :
    2 * cap q + 2 * q * cap q * (Real.log (1 / cap q) + 1) ≤ 1 / (2 * (q : ℝ)) := by
  have hqr : (16 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  have hlogq : 1 ≤ Real.log q := by
    rw [Real.le_log_iff_exp_le hqpos]
    have := Real.exp_one_lt_d9
    linarith
  have hLpos : 0 < Real.log q := by linarith
  set L := Real.log q with hL
  have hcap : cap q = 1 / (32 * (q : ℝ) ^ 2 * L) := rfl
  have hcpos : 0 < cap q := by rw [hcap]; positivity
  have hlog1c : Real.log (1 / cap q) = Real.log 32 + 2 * L + Real.log L := by
    rw [hcap, one_div_one_div, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  have hloglog : Real.log L ≤ L - 1 := Real.log_le_sub_one_of_pos hLpos
  have h32 : Real.log 32 ≤ 3 * L := by
    rw [hL, ← Real.log_rpow hqpos]
    apply Real.log_le_log (by norm_num)
    have : (q : ℝ) ^ (3 : ℝ) = (q : ℝ) ^ (3 : ℕ) := by norm_cast
    rw [this]; nlinarith
  have hbound : Real.log (1 / cap q) + 1 ≤ 6 * L := by rw [hlog1c]; linarith
  have hstep : 2 * cap q + 2 * q * cap q * (Real.log (1 / cap q) + 1) ≤ 16 * q * cap q * L := by
    have h1 : 2 * q * cap q * (Real.log (1 / cap q) + 1) ≤ 2 * q * cap q * (6 * L) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    have h2 : 2 * cap q ≤ 4 * q * cap q * L := by
      have : (1 : ℝ) ≤ 2 * q * L := by nlinarith
      nlinarith
    nlinarith
  have heq : 16 * q * cap q * L = 1 / (2 * (q : ℝ)) := by
    rw [hcap]; field_simp; ring
  linarith

end FSAA_TOTAL

open FSAA_TOTAL in
theorem solution {n m : ℕ} (X : Instance n m) (q : ℕ) (h : SlackAssumptions X q)
    (D : Fin n → FiniteLaw (Finset (Fin m)))
    (hD : ∀ i ∈ active X, certificate (X.value i) (X.entitlement i) (target X i) (D i))
    (x : Fin n → Finset (Fin m) → ℝ) (hx : Vertex X q D x) :
    ∑ i ∈ fractionalAgents X q D x, X.entitlement i ≤ 1 / (2 * (q : ℝ)) := by
  classical
  have hq : 16 ≤ q := h.1.2.1
  have hqr : (16 : ℝ) ≤ q := by exact_mod_cast hq
  have hcpos : 0 < cap q := by
    unfold cap
    have : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
    positivity
  have hb : ∀ i, X.entitlement i ≤ cap q := h.2.1
  let f : Fin n → ℝ → ℝ := fun i => (Iic (X.entitlement i)).indicator (fun _ => (1 : ℝ))
  have hfint : ∀ i, IntegrableOn (f i) (Ioc 0 (cap q)) := by
    intro i
    exact (integrableOn_const (by simp)).indicator measurableSet_Iic
  have hsum : ∑ i ∈ fractionalAgents X q D x, X.entitlement i =
      ∫ z in Ioc 0 (cap q), ∑ i ∈ fractionalAgents X q D x, f i z := by
    rw [integral_finsetSum _ (fun i _ => hfint i)]
    apply Finset.sum_congr rfl
    intro i _
    exact (indicator_integral _ _ (X.entitlement_pos i) (hb i)).symm
  have hcount : ∀ z ∈ Ioc 0 (cap q),
      ∑ i ∈ fractionalAgents X q D x, f i z ≤ 2 + 2 * (q : ℝ) * Real.log (1 / z) := by
    intro z hz
    obtain ⟨h1, h2⟩ := count_fractional_agents X q h D hD x hx z hz.1 hz.2
    have heq : ∑ i ∈ fractionalAgents X q D x, f i z =
        ((fractionalAbove X q D x z).card : ℝ) := by
      unfold fractionalAbove
      rw [Finset.card_filter]
      push_cast
      apply Finset.sum_congr rfl
      intro i _
      simp only [f, indicator, mem_Iic]
    rw [heq]
    exact le_trans (by exact_mod_cast h1) h2
  have hgint : IntegrableOn (fun z : ℝ => 2 + 2 * (q : ℝ) * Real.log (1 / z)) (Ioc 0 (cap q)) := by
    have hfun : (fun z : ℝ => 2 + 2 * (q : ℝ) * Real.log (1 / z)) =
        fun z => 2 + (2 * (q : ℝ)) * (- Real.log z) := by
      funext z; rw [one_div, Real.log_inv]
    rw [hfun]
    have := (intervalIntegrable_const (c := (2 : ℝ))).add
      ((intervalIntegral.intervalIntegrable_log' (a := 0) (b := cap q)).neg.const_mul (2 * (q : ℝ)))
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hcpos.le).mp this
  rw [hsum]
  calc ∫ z in Ioc 0 (cap q), ∑ i ∈ fractionalAgents X q D x, f i z
      ≤ ∫ z in Ioc 0 (cap q), (2 + 2 * (q : ℝ) * Real.log (1 / z)) :=
        setIntegral_mono_on (integrable_finsetSum _ (fun i _ => hfint i)) hgint
          measurableSet_Ioc hcount
    _ = 2 * cap q + 2 * q * cap q * (Real.log (1 / cap q) + 1) := log_integral _ _ hcpos
    _ ≤ 1 / (2 * (q : ℝ)) := numerics q hq
