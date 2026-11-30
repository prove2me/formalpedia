-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.head_margin_light
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:25:05.883176+00:00
-- url     : https://prove2.me/submissions/0c185002-0296-4b38-a573-86ae761e895a

import Definitions.hex_fc.hex_0f.Def_IdentityTesting39_ExactRadius_HeadLaws

open scoped BigOperators

namespace HMm
open IdentityTesting39.ExactRadius

lemma prep_basic {q lo hi p : ℝ} (hq : 0 ≤ q) (hP : HeadPrepared q lo hi p) :
    0 < p ∧ p ≤ 1 ∧ 0 ≤ lo ∧ lo ≤ hi ∧ q ≤ tpMean lo hi p ∧ q ≤ hi ∧ 0 ≤ tpVar lo hi p := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hP
  have hv : 0 ≤ tpVar lo hi p := by
    unfold tpVar; exact mul_nonneg (mul_nonneg h2 (by linarith)) (sq_nonneg _)
  rcases h5 with ⟨hp, hl⟩ | ⟨hq0, hp1, hp2, hl, hs⟩ | ⟨hq0, hp1, hp2, hl, hs⟩
  · subst hp; subst hl; refine ⟨by norm_num, le_rfl, h0, h1, h4, ?_, hv⟩
    unfold tpMean at h4; linarith
  · exact ⟨by linarith, h3, h0, h1, h4, by linarith, hv⟩
  · exact ⟨hp1, h3, h0, h1, h4, by linarith, hv⟩

lemma disp_eq (q lo hi p : ℝ) :
    tpDisp q lo hi p = tpVar lo hi p + (tpMean lo hi p - q)^2 := by
  unfold tpDisp tpVar tpMean; ring

lemma col_nonneg {q w : ℝ} (hw : 0 ≤ w) : 0 ≤ collisionCost q w := by
  unfold collisionCost; exact div_nonneg (sq_nonneg _) (by positivity)

lemma col_small {q w : ℝ} (hq : 0 < q) (hw : 0 ≤ w) (hwq : w ≤ q^2) :
    w^2/(2*q^2) ≤ collisionCost q w := by
  unfold collisionCost
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)

lemma col_large {q w : ℝ} (hwq : q^2 ≤ w) (hw : 0 < w) :
    w/2 ≤ collisionCost q w := by
  unfold collisionCost
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith

lemma w_le {q w : ℝ} (hq : 0 ≤ q) (hw : 0 ≤ w) :
    w ≤ q * Real.sqrt (2*collisionCost q w) + 2*collisionCost q w := by
  have hc := col_nonneg (q := q) hw
  rcases le_or_gt w (q^2) with h | h
  · rcases eq_or_lt_of_le hq with hq0 | hq0
    · subst hq0; nlinarith
    · have h1 := col_small hq0 hw h
      have : w ≤ q * Real.sqrt (2*collisionCost q w) := by
        have h2 : w^2 / q^2 ≤ 2*collisionCost q w := by
          have : w^2/(2*q^2) = (w^2/q^2)/2 := by field_simp
          linarith
        have h3 : w / q ≤ Real.sqrt (2*collisionCost q w) := by
          apply Real.le_sqrt_of_sq_le
          rw [div_pow]; exact h2
        rw [div_le_iff₀ hq0] at h3; linarith
      linarith
  · have := col_large h.le (by nlinarith [sq_nonneg q])
    have : 0 ≤ q * Real.sqrt (2*collisionCost q w) := mul_nonneg hq (Real.sqrt_nonneg _)
    linarith

lemma tri_nonneg {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) : 0 ≤ triangularCost q r := by
  unfold triangularCost; exact div_nonneg (sq_nonneg _) (by linarith)

lemma tri_shift {q m h : ℝ} (hq : 0 < q) (hm : q ≤ m) (hh : 0 ≤ h) :
    triangularCost q (m+h) ≤ 2*triangularCost q m + h^2/q := by
  unfold triangularCost
  have h1 : (m + h - q)^2/(m+h+q) ≤ (2*(m-q)^2 + 2*h^2)/(m+h+q) :=
    div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (m-q-h)]) (by linarith)
  have h2 : (2*(m-q)^2)/(m+h+q) ≤ 2*((m-q)^2/(m+q)) := by
    rw [mul_div_assoc]; apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
  have h3 : (2*h^2)/(m+h+q) ≤ h^2/q := by
    rw [div_le_div_iff₀ (by linarith) hq]; nlinarith [sq_nonneg h]
  rw [add_div] at h1; linarith

lemma hell_le_tri {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) :
    (Real.sqrt r - Real.sqrt q)^2 ≤ triangularCost q r := by
  unfold triangularCost
  rcases eq_or_lt_of_le (add_nonneg hr hq) with h | h
  · have hr0 : r = 0 := by linarith
    have hq0 : q = 0 := by linarith
    subst hr0; subst hq0; simp
  · have hsr := Real.sq_sqrt hr
    have hsq := Real.sq_sqrt hq
    have hs : (Real.sqrt r - Real.sqrt q) * (Real.sqrt r + Real.sqrt q) = r - q := by nlinarith
    rw [le_div_iff₀ h]
    have hA : r + q ≤ (Real.sqrt r + Real.sqrt q)^2 := by
      nlinarith [Real.sqrt_nonneg r, Real.sqrt_nonneg q, mul_nonneg (Real.sqrt_nonneg r) (Real.sqrt_nonneg q)]
    calc (Real.sqrt r - Real.sqrt q)^2 * (r+q) ≤ (Real.sqrt r - Real.sqrt q)^2 * (Real.sqrt r + Real.sqrt q)^2 :=
          mul_le_mul_of_nonneg_left hA (sq_nonneg _)
      _ = (r-q)^2 := by rw [← hs]; ring

lemma hell_head {h r : ℝ} (hh : 0 < h) (hr : 0 ≤ r) :
    (Real.sqrt r - Real.sqrt h)^2 ≤ (r-h)^2/h := by
  have hsr := Real.sq_sqrt hr
  have hsh := Real.sq_sqrt hh.le
  have hs : (Real.sqrt r - Real.sqrt h) * (Real.sqrt r + Real.sqrt h) = r - h := by nlinarith
  rw [le_div_iff₀ hh]
  have hA : h ≤ (Real.sqrt r + Real.sqrt h)^2 := by
    nlinarith [Real.sqrt_nonneg r, Real.sqrt_nonneg h, mul_nonneg (Real.sqrt_nonneg r) (Real.sqrt_nonneg h)]
  calc (Real.sqrt r - Real.sqrt h)^2 * h ≤ (Real.sqrt r - Real.sqrt h)^2 * (Real.sqrt r + Real.sqrt h)^2 :=
        mul_le_mul_of_nonneg_left hA (sq_nonneg _)
    _ = (r-h)^2 := by rw [← hs]; ring

lemma xvar_le_var {q lo hi p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    tpExcessVar q lo hi p ≤ tpVar lo hi p := by
  unfold tpExcessVar tpVar
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hp0 (by linarith))
  have : |max (hi - q) 0 - max (lo - q) 0| ≤ |hi - lo| := by
    have := abs_max_sub_max_le_abs (hi - q) (lo - q) 0
    simpa using this
  nlinarith [sq_abs (max (hi - q) 0 - max (lo - q) 0), sq_abs (hi - lo), abs_nonneg (max (hi - q) 0 - max (lo - q) 0)]

lemma aug_mean (lo hi p h : ℝ) (hp : 0 < p) :
    tpMean lo (hi + h/p) p = tpMean lo hi p + h := by
  unfold tpMean; field_simp; ring

lemma aug_excess {q lo hi p h : ℝ} (hp : 0 < p) (hqh : q ≤ hi) (hh : 0 ≤ h) :
    tpExcess q lo (hi + h/p) p = tpExcess q lo hi p + h := by
  unfold tpExcess
  have h1 : 0 ≤ h/p := div_nonneg hh hp.le
  rw [max_eq_left (by linarith : (0:ℝ) ≤ hi + h/p - q), max_eq_left (by linarith : (0:ℝ) ≤ hi - q)]
  field_simp; ring

lemma aug_var_local {lo hi p h : ℝ} (hp : 1/2 ≤ p) (hp1 : p ≤ 1) (hlh : lo ≤ hi) (hh : 0 ≤ h) :
    tpVar lo (hi + h/p) p ≤ 2*tpVar lo hi p + 2*h^2 := by
  unfold tpVar
  have hp0 : 0 < p := by linarith
  have hx : hi + h/p - lo = (hi - lo) + h/p := by ring
  rw [hx]
  have h1 : ((hi - lo) + h/p)^2 ≤ 2*(hi-lo)^2 + 2*(h/p)^2 := by nlinarith [sq_nonneg (hi - lo - h/p)]
  have h2 : p*(1-p)*(h/p)^2 ≤ h^2 := by
    rw [div_pow]
    have : p*(1-p)*(h^2/p^2) = (1-p)/p * h^2 := by field_simp
    rw [this]
    have : (1-p)/p ≤ 1 := by rw [div_le_one hp0]; linarith
    nlinarith [sq_nonneg h]
  have hpp : 0 ≤ p*(1-p) := mul_nonneg hp0.le (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h1 hpp]

lemma aug_var_sparse {q hi p s : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hq : 0 < q) (hm : q ≤ p*hi)
    (hs : 0 ≤ s) :
    tpVar 0 (hi + s*q/p) p ≤ (1+s)^2 * tpVar 0 hi p := by
  unfold tpVar
  have hhi : 0 ≤ hi := by
    by_contra h; push Not at h; nlinarith
  have h1 : s*q/p ≤ hi*s := by
    rw [div_le_iff₀ hp]; nlinarith
  have h2 : 0 ≤ hi + s*q/p - 0 := by have := div_nonneg (mul_nonneg hs hq.le) hp.le; linarith
  have h3 : (hi + s*q/p - 0)^2 ≤ ((1+s)*(hi - 0))^2 := by
    apply pow_le_pow_left₀ h2; nlinarith
  have hpp : 0 ≤ p*(1-p) := mul_nonneg hp.le (by linarith)
  calc p*(1-p)*(hi + s*q/p - 0)^2 ≤ p*(1-p)*((1+s)*(hi - 0))^2 := mul_le_mul_of_nonneg_left h3 hpp
    _ = (1+s)^2 * (p*(1-p)*(hi-0)^2) := by ring

lemma tp_support {lo hi p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hlh : lo ≤ hi) :
    max ((hi - tpMean lo hi p)^2) ((lo - tpMean lo hi p)^2) ≤ (hi - lo)^2 := by
  unfold tpMean
  apply max_le
  · have : hi - (lo + p*(hi-lo)) = (1-p)*(hi-lo) := by ring
    rw [this, mul_pow]
    have : (1-p)^2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (hi-lo)]
  · have : lo - (lo + p*(hi-lo)) = -(p*(hi-lo)) := by ring
    rw [this, neg_sq, mul_pow]
    have : p^2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (hi-lo)]

/-- local coordinate facts -/
lemma local_facts {q lo hi p : ℝ} (hP : HeadPrepared q lo hi p) (hlo : 0 < lo) (hp : p < 1) :
    1/2 ≤ p ∧ 0 < q ∧ lo + hi = 2*q ∧ lo < q ∧
    tpDisp q lo hi p = (hi - q)^2 ∧ tpVar lo hi p ≤ (hi-q)^2 ∧ 0 < hi - q ∧ hi - q ≤ q := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hP
  rcases h5 with ⟨hp', hl⟩ | ⟨hq0, hp1, hp2, hl, hs⟩ | ⟨hq0, hp1, hp2, hl, hs⟩
  · exact absurd hp' (ne_of_lt hp)
  · have hlo' : lo = 2*q - hi := by linarith
    refine ⟨hp1, hq0, hs, hl, ?_, ?_, by linarith, by linarith⟩
    · unfold tpDisp; rw [hlo']; ring
    · unfold tpVar; rw [hlo']
      have : hi - (2*q - hi) = 2*(hi-q) := by ring
      rw [this]; nlinarith [sq_nonneg (hi-q), sq_nonneg (2*p-1)]
  · exact absurd hl (ne_of_gt hlo)

/-- coordinates outside A: deterministic or sparse -/
lemma nonlocal_cases {q lo hi p : ℝ} (hP : HeadPrepared q lo hi p) (hn : ¬ (0 < lo ∧ p < 1)) :
    (p = 1 ∧ lo = hi) ∨ (lo = 0 ∧ 2*q ≤ hi ∧ 0 < p ∧ p < 1 ∧ 0 < q) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hP
  rcases h5 with ⟨hp', hl⟩ | ⟨hq0, hp1, hp2, hl, hs⟩ | ⟨hq0, hp1, hp2, hl, hs⟩
  · exact Or.inl ⟨hp', hl⟩
  · have : lo = 0 := by
      by_contra hne; exact hn ⟨lt_of_le_of_ne h0 (Ne.symm hne), hp2⟩
    exact Or.inr ⟨this, by linarith, by linarith, hp2, hq0⟩
  · exact Or.inr ⟨hl, hs, hp1, hp2, hq0⟩

lemma sparse_facts {q hi p : ℝ} (hhi : 2*q ≤ hi) (hp0 : 0 < p) (hp1 : p < 1) (hq : 0 < q) :
    q^2 ≤ tpDisp q 0 hi p ∧ tpVar 0 hi p ≤ tpDisp q 0 hi p := by
  constructor
  · unfold tpDisp
    have h1 : q^2 ≤ (hi - q)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hp0.le]
  · rw [disp_eq]; nlinarith [sq_nonneg (tpMean 0 hi p - q)]

/-- deficit of a prepared law: d = q + e - m, 0 ≤ d, 4 d² ≤ v -/
lemma deficit_bound {q lo hi p : ℝ} (hq : 0 ≤ q) (hP : HeadPrepared q lo hi p) :
    0 ≤ q + tpExcess q lo hi p - tpMean lo hi p ∧
    4*(q + tpExcess q lo hi p - tpMean lo hi p)^2 ≤ tpVar lo hi p := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hP
  rcases h5 with ⟨hp', hl⟩ | ⟨hq0, hp1, hp2, hl, hs⟩ | ⟨hq0, hp1, hp2, hl, hs⟩
  · subst hp'; subst hl
    unfold tpMean at h4
    have : q + tpExcess q lo lo 1 - tpMean lo lo 1 = 0 := by
      unfold tpExcess tpMean; rw [max_eq_left (by linarith : (0:ℝ) ≤ lo - q)]; ring
    rw [this]; unfold tpVar; simp
  · have hlo' : lo = 2*q - hi := by linarith
    have hd : q + tpExcess q lo hi p - tpMean lo hi p = (1-p)*(hi-q) := by
      unfold tpExcess tpMean
      rw [max_eq_right (by linarith : lo - q ≤ 0), max_eq_left (by linarith : (0:ℝ) ≤ hi - q), hlo']
      ring
    rw [hd]
    refine ⟨mul_nonneg (by linarith) (by linarith), ?_⟩
    unfold tpVar; rw [hlo']
    have : hi - (2*q - hi) = 2*(hi-q) := by ring
    rw [this]
    have hpp : (1-p)^2 ≤ p*(1-p) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hpp (sq_nonneg (hi-q))]
  · subst hl
    have hd : q + tpExcess q 0 hi p - tpMean 0 hi p = (1-p)*q := by
      unfold tpExcess tpMean
      rw [max_eq_right (by linarith : (0:ℝ) - q ≤ 0), max_eq_left (by linarith : (0:ℝ) ≤ hi - q)]
      ring
    rw [hd]
    refine ⟨mul_nonneg (by linarith) hq, ?_⟩
    unfold tpVar
    have hm : q ≤ p*hi := by unfold tpMean at h4; linarith
    have hA : q^2 ≤ (p*hi)^2 := by nlinarith
    have hB : 4*p*(1-p) ≤ 1 := by nlinarith [sq_nonneg (2*p-1)]
    -- 4(1-p)^2 q^2 ≤ p(1-p) hi^2
    have hC : 4*(1-p)*q^2*p ≤ p^2*hi^2 := by nlinarith
    have hD : 4*(1-p)*q^2 ≤ p*hi^2 := by
      have : p * (4*(1-p)*q^2) ≤ p*(p*hi^2) := by nlinarith
      exact le_of_mul_le_mul_left this hp1
    have : 4*((1-p)*q)^2 = (1-p)*(4*(1-p)*q^2) := by ring
    rw [this]
    have : p*(1-p)*(hi-0)^2 = (1-p)*(p*hi^2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hD (by linarith)

lemma sum_w_bound {ι : Type} (T : Finset ι) (q w : ι → ℝ) (hq : ∀ i ∈ T, 0 ≤ q i)
    (hw : ∀ i ∈ T, 0 ≤ w i) {α n j : ℝ} (hα : 0 ≤ α) (hsq : ∑ i ∈ T, q i ^ 2 ≤ α^2)
    (hn : 0 < n) (hnα : 1 ≤ n*α) (hj : 0 ≤ j)
    (hC : n^2 * ∑ i ∈ T, collisionCost (q i) (w i) ≤ j) :
    n * ∑ i ∈ T, w i ≤ α * (Real.sqrt (2*j) + 2*j) := by
  set C := ∑ i ∈ T, collisionCost (q i) (w i) with hCdef
  have hC0 : 0 ≤ C := Finset.sum_nonneg (fun i hi => col_nonneg (hw i hi))
  have h1 : ∑ i ∈ T, w i ≤ ∑ i ∈ T, (q i * Real.sqrt (2*collisionCost (q i) (w i))) + 2*C := by
    rw [hCdef, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i hi => w_le (hq i hi) (hw i hi))
  have h2 : ∑ i ∈ T, (q i * Real.sqrt (2*collisionCost (q i) (w i))) ≤ α * Real.sqrt (2*C) := by
    have := Real.sum_mul_le_sqrt_mul_sqrt T q (fun i => Real.sqrt (2*collisionCost (q i) (w i)))
    have hs : ∑ i ∈ T, Real.sqrt (2*collisionCost (q i) (w i))^2 = 2*C := by
      rw [hCdef, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (by have := col_nonneg (q := q i) (hw i hi); linarith))
    rw [hs] at this
    have hq2 : Real.sqrt (∑ i ∈ T, q i ^ 2) ≤ α := by
      rw [Real.sqrt_le_left hα]; exact hsq
    calc _ ≤ _ := this
      _ ≤ α * Real.sqrt (2*C) := mul_le_mul_of_nonneg_right hq2 (Real.sqrt_nonneg _)
  have hCj : C ≤ j/n^2 := by rw [le_div_iff₀ (by positivity)]; linarith
  have h3 : n * Real.sqrt (2*C) ≤ Real.sqrt (2*j) := by
    have : n * Real.sqrt (2*C) = Real.sqrt (n^2*(2*C)) := by
      rw [Real.sqrt_mul (sq_nonneg n) (2*C), Real.sqrt_sq hn.le]
    rw [this]; apply Real.sqrt_le_sqrt; nlinarith
  have h4 : n * (2*C) ≤ 2*j*α := by
    have : n*C ≤ j/n := by
      rw [le_div_iff₀ hn]; nlinarith
    have : j/n ≤ j*α := by
      rw [div_le_iff₀ hn]; nlinarith
    nlinarith
  calc n * ∑ i ∈ T, w i ≤ n * (α * Real.sqrt (2*C) + 2*C) := by
        apply mul_le_mul_of_nonneg_left _ hn.le; linarith
    _ = α * (n * Real.sqrt (2*C)) + n*(2*C) := by ring
    _ ≤ α * Real.sqrt (2*j) + 2*j*α := by
        have := mul_le_mul_of_nonneg_left h3 hα; linarith
    _ = α * (Real.sqrt (2*j) + 2*j) := by ring

lemma sum_shift_bound {ι : Type} (T : Finset ι) (q m : ι → ℝ) (hq : ∀ i ∈ T, 0 ≤ q i)
    (hm : ∀ i ∈ T, q i ≤ m i) {α n j : ℝ} (hαd : α = ∑ i ∈ T, q i)
    (hn : 0 < n) (hnα : 1 ≤ n*α) (hj : 0 ≤ j) (hj1 : j ≤ 1) (hα1 : α ≤ 1)
    (hM : n * ∑ i ∈ T, triangularCost (q i) (m i) ≤ j) :
    0 ≤ ∑ i ∈ T, (m i - q i) ∧ n * (∑ i ∈ T, (m i - q i))^2 ≤ 4*j ∧
      (∑ i ∈ T, (m i - q i))^2 ≤ 4*j*α := by
  set Δ := ∑ i ∈ T, (m i - q i)
  set M := ∑ i ∈ T, triangularCost (q i) (m i)
  have hΔ0 : 0 ≤ Δ := Finset.sum_nonneg (fun i hi => by linarith [hm i hi])
  have hα0 : 0 ≤ α := by rw [hαd]; exact Finset.sum_nonneg hq
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun i hi => tri_nonneg (hq i hi) (le_trans (hq i hi) (hm i hi)))
  have hCS : Δ^2 ≤ M * (2*α + Δ) := by
    have key := Finset.sum_mul_sq_le_sq_mul_sq T (fun i => (m i - q i)/Real.sqrt (m i + q i))
      (fun i => Real.sqrt (m i + q i))
    have e1 : ∑ i ∈ T, (m i - q i)/Real.sqrt (m i + q i) * Real.sqrt (m i + q i) = Δ := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have h0 : 0 ≤ m i + q i := by linarith [hq i hi, hm i hi]
      rcases eq_or_lt_of_le h0 with h | h
      · have : m i = q i := by linarith [hq i hi, hm i hi]
        rw [this]; simp
      · rw [div_mul_cancel₀]; exact (Real.sqrt_pos.2 h).ne'
    have e2 : ∑ i ∈ T, ((m i - q i)/Real.sqrt (m i + q i))^2 = M := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have h0 : 0 ≤ m i + q i := by linarith [hq i hi, hm i hi]
      unfold triangularCost
      rw [div_pow, Real.sq_sqrt h0]
    have e3 : ∑ i ∈ T, Real.sqrt (m i + q i)^2 = 2*α + Δ := by
      rw [Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (by linarith [hq i hi, hm i hi] : 0 ≤ m i + q i))]
      rw [hαd]
      have : ∑ i ∈ T, (m i + q i) = ∑ i ∈ T, (m i - q i) + 2 * ∑ i ∈ T, q i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [this]; ring
    rw [e1, e2, e3] at key; exact key
  have hMj : M ≤ j/n := by rw [le_div_iff₀ hn]; linarith
  have hjn : j/n ≤ j*α := by rw [div_le_iff₀ hn]; nlinarith
  have hnM : n*M ≤ j := by linarith
  have hsq : n * Δ^2 ≤ 4*j := by
    rcases le_or_gt Δ (2*α) with h | h
    · have : Δ^2 ≤ M*(4*α) := le_trans hCS (by nlinarith)
      have : n*Δ^2 ≤ (n*M)*(4*α) := by nlinarith
      have : (n*M)*(4*α) ≤ j*(4*α) := by nlinarith
      nlinarith
    · have h2 : Δ^2 ≤ 2*M*Δ := by nlinarith
      have h3 : Δ ≤ 2*M := by
        rcases eq_or_lt_of_le hΔ0 with h0 | h0
        · rw [← h0]; linarith
        · nlinarith
      have : n*Δ^2 ≤ 2*(n*M)*Δ := by nlinarith
      have : 2*(n*M)*Δ ≤ 2*j*(2*M) := by nlinarith
      have : M ≤ 1 := by
        have : j*α ≤ j := by
          nlinarith
        linarith
      nlinarith
  refine ⟨hΔ0, hsq, ?_⟩
  have : Δ^2 ≤ 4*j/n := by rw [le_div_iff₀ hn]; linarith
  have : 4*j/n ≤ 4*j*α := by rw [div_le_iff₀ hn]; nlinarith
  linarith

lemma na2_bound {n a q ρ : ℝ} (hn : 0 < n) (hq0 : 0 < q) (hρ : 0 < ρ) (haq : a^2 ≤ q^2)
    (hΦ : n^2 * collisionCost q (a^2) ≤ ρ^2) :
    a^4 ≤ 2*q^2 * collisionCost q (a^2) ∧ n * a^2 ≤ 3/2 * q * ρ := by
  have hcol : a^4/(2*q^2) ≤ collisionCost q (a^2) := by
    have := col_small hq0 (sq_nonneg a) haq
    have e : (a^2)^2 = a^4 := by ring
    rw [e] at this; exact this
  have hc2 : a^4 ≤ 2*q^2 * collisionCost q (a^2) := by
    rw [div_le_iff₀ (by positivity)] at hcol; linarith
  refine ⟨hc2, ?_⟩
  have hna4 : n^2 * a^4 ≤ 2*q^2*ρ^2 := by
    have h1 : n^2 * a^4 ≤ n^2 * (2*q^2 * collisionCost q (a^2)) :=
      mul_le_mul_of_nonneg_left hc2 (by positivity)
    have h2 : n^2 * (2*q^2 * collisionCost q (a^2)) = 2*q^2*(n^2*collisionCost q (a^2)) := by ring
    have h3 : 2*q^2*(n^2*collisionCost q (a^2)) ≤ 2*q^2*ρ^2 :=
      mul_le_mul_of_nonneg_left hΦ (by positivity)
    linarith
  have h1 : (n*a^2)^2 ≤ (3/2*q*ρ)^2 := by
    have e1 : (n*a^2)^2 = n^2*a^4 := by ring
    have e2 : (3/2*q*ρ)^2 = 9/4*(q^2*ρ^2) := by ring
    rw [e1, e2]
    have : 0 ≤ q^2*ρ^2 := by positivity
    linarith
  have h2 : 0 ≤ 3/2*q*ρ := by positivity
  exact (pow_le_pow_iff_left₀ (mul_nonneg hn.le (sq_nonneg a)) h2 two_ne_zero).1 h1

lemma local_supp {n a h q ρ D : ℝ} (hn : 0 < n) (hq : 0 ≤ q) (hρ1 : ρ ≤ 1/10^7)
    (hD0 : 0 ≤ D) (hD : D ≤ 2*a + 2*h) (ha0 : 0 ≤ a) (hh0 : 0 ≤ h)
    (hna2 : n * a^2 ≤ 3/2 * q * ρ) (hnh : n * h^2 ≤ 1602*ρ*q) :
    n * D^2 ≤ q := by
  have h4 : D^2 ≤ 8*a^2 + 8*h^2 := by
    have : D^2 ≤ (2*a+2*h)^2 := pow_le_pow_left₀ hD0 hD 2
    nlinarith [sq_nonneg (a - h)]
  have h5 : n*D^2 ≤ n*(8*a^2 + 8*h^2) := mul_le_mul_of_nonneg_left h4 hn.le
  have h6 : n*(8*a^2 + 8*h^2) = 8*(n*a^2) + 8*(n*h^2) := by ring
  have h7 : 8*(3/2*q*ρ) + 8*(1602*ρ*q) ≤ q := by
    have : 8*(3/2*q*ρ) + 8*(1602*ρ*q) = q*(12828*ρ) := by ring
    rw [this]
    have : 12828*ρ ≤ 1 := by
      have : (12828:ℝ) * (1/10^7) ≤ 1 := by norm_num
      nlinarith
    nlinarith
  linarith

lemma local_var2 {n v' a h q m Φ s : ℝ} (hn : 0 < n) (hq0 : 0 < q) (hqm : q ≤ m)
    (hv'0 : 0 ≤ v') (hv' : v' ≤ 2*a^2 + 2*h^2) (hc2 : a^4 ≤ 2*q^2 * Φ) (hh : h = s*q) :
    n^2 * v'^2 / m^2 ≤ 16 * (n^2 * Φ) + 8 * n^2 * s^4 * q^2 := by
  have hv'2 : v'^2 ≤ 8*a^4 + 8*h^4 := by
    have := pow_le_pow_left₀ hv'0 hv' 2
    nlinarith [sq_nonneg (a^2 - h^2)]
  have hm2 : q^2 ≤ m^2 := pow_le_pow_left₀ hq0.le hqm 2
  have hq2 : 0 < q^2 := by positivity
  have hstep1 : n^2 * v'^2 / m^2 ≤ n^2 * v'^2 / q^2 :=
    div_le_div_of_nonneg_left (by positivity) hq2 hm2
  have hstep2 : n^2 * v'^2 / q^2 ≤ n^2 * (8*a^4 + 8*h^4) / q^2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv'2 (by positivity)) hq2.le
  have hstep3 : n^2 * (8*a^4 + 8*h^4) / q^2 ≤ 16 * (n^2 * Φ) + 8 * n^2 * s^4 * q^2 := by
    rw [div_le_iff₀ hq2, hh]
    have e : n^2 * (8*a^4 + 8*(s*q)^4) = 8*n^2*a^4 + 8 * n^2 * s^4 * q^2 * q^2 := by ring
    rw [e]
    have : 8*n^2*a^4 ≤ 16 * (n^2 * Φ) * q^2 := by
      have := mul_le_mul_of_nonneg_left hc2 (by positivity : (0:ℝ) ≤ 8*n^2)
      linarith
    nlinarith
  linarith

/-- per-coordinate facts for the proportional (light) augmentation hi' = hi + s q / p -/
lemma light_coord {q lo hi p s n ρ : ℝ} (hq : 0 ≤ q) (hP : HeadPrepared q lo hi p)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1/2) (hn : 0 < n) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1/10^7)
    (hΦ : n^2 * collisionCost q (tpDisp q lo hi p) ≤ ρ^2) (hns : n * s^2 * q ≤ 1602*ρ) :
    tpMean lo (hi + s*q/p) p = tpMean lo hi p + s*q ∧
    tpExcess q lo (hi + s*q/p) p = tpExcess q lo hi p + s*q ∧
    (0 ≤ lo ∧ lo ≤ hi + s*q/p ∧ 0 ≤ p ∧ p ≤ 1) ∧
    0 ≤ tpVar lo (hi + s*q/p) p ∧
    tpVar lo (hi + s*q/p) p ≤ 9/4 * tpVar lo hi p + 2*(s*q)^2 ∧
    (Real.sqrt (tpMean lo (hi + s*q/p) p) - Real.sqrt q)^2 ≤
      2*triangularCost q (tpMean lo hi p) + s^2*q ∧
    (¬ (0 < lo ∧ p < 1) → tpVar lo (hi + s*q/p) p ≤ 9/2 * collisionCost q (tpDisp q lo hi p)) ∧
    ((0 < lo ∧ p < 1) →
      0 < tpMean lo (hi + s*q/p) p ∧
      n * max ((hi + s*q/p - tpMean lo (hi + s*q/p) p)^2) ((lo - tpMean lo (hi + s*q/p) p)^2) ≤
        tpMean lo (hi + s*q/p) p ∧
      n^2 * (tpVar lo (hi + s*q/p) p)^2 / (tpMean lo (hi + s*q/p) p)^2 ≤
        16 * (n^2 * collisionCost q (tpDisp q lo hi p)) + 8 * n^2 * s^4 * q^2) := by
  obtain ⟨hp0, hp1, hlo0, hlohi, hqm, hqhi, hv0⟩ := prep_basic hq hP
  have hh0 : 0 ≤ s*q := mul_nonneg hs0 hq
  have hmean := aug_mean lo hi p (s*q) hp0
  have hexc := aug_excess (q := q) (lo := lo) hp0 hqhi hh0
  have hhp : 0 ≤ s*q/p := div_nonneg hh0 hp0.le
  have hv'0 : 0 ≤ tpVar lo (hi + s*q/p) p := by
    unfold tpVar; exact mul_nonneg (mul_nonneg hp0.le (by linarith)) (sq_nonneg _)
  have hm0 : 0 ≤ tpMean lo hi p := le_trans hq hqm
  have hhell : (Real.sqrt (tpMean lo (hi + s*q/p) p) - Real.sqrt q)^2 ≤
      2*triangularCost q (tpMean lo hi p) + s^2*q := by
    rw [hmean]
    refine le_trans (hell_le_tri hq (by linarith)) ?_
    rcases eq_or_lt_of_le hq with hq0 | hq0
    · subst hq0; simp only [mul_zero, add_zero]
      have := tri_nonneg (le_refl (0:ℝ)) hm0; linarith
    · have := tri_shift hq0 hqm hh0
      have e : (s*q)^2/q = s^2*q := by field_simp
      linarith
  have hnonA : ¬ (0 < lo ∧ p < 1) → tpVar lo (hi + s*q/p) p ≤ 9/4 * tpVar lo hi p ∧
      tpVar lo (hi + s*q/p) p ≤ 9/2 * collisionCost q (tpDisp q lo hi p) := by
    intro hA
    rcases nonlocal_cases hP hA with ⟨hp, _⟩ | ⟨hl, hhi, hp0', hp1', hq0⟩
    · have : tpVar lo (hi + s*q/p) p = 0 := by unfold tpVar; rw [hp]; ring
      have hΦ0 : 0 ≤ collisionCost q (tpDisp q lo hi p) := by
        apply col_nonneg; rw [disp_eq]; nlinarith [sq_nonneg (tpMean lo hi p - q)]
      rw [this]; constructor <;> linarith
    · subst hl
      have hm' : q ≤ p*hi := by unfold tpMean at hqm; linarith
      have h1 := aug_var_sparse hp0 hp1 hq0 hm' hs0
      have h2 : (1+s)^2 ≤ 9/4 := by nlinarith
      have h3 : (1+s)^2 * tpVar 0 hi p ≤ 9/4 * tpVar 0 hi p := mul_le_mul_of_nonneg_right h2 hv0
      obtain ⟨hd1, hd2⟩ := sparse_facts hhi hp0' hp1' hq0
      have h4 := col_large hd1 (lt_of_lt_of_le (by positivity) hd1)
      constructor <;> linarith
  refine ⟨hmean, hexc, ⟨hlo0, by linarith, hp0.le, hp1⟩, hv'0, ?_, hhell, fun hA => (hnonA hA).2, ?_⟩
  · by_cases hA : 0 < lo ∧ p < 1
    · obtain ⟨hp12, hq0, hsum, hlq, hdisp, hvle, ha0, haq⟩ := local_facts hP hA.1 hA.2
      have := aug_var_local hp12 hp1 hlohi hh0
      linarith
    · have := (hnonA hA).1
      have : 0 ≤ (s*q)^2 := sq_nonneg _
      linarith
  · intro hA
    obtain ⟨hp12, hq0, hsum, hlq, hdisp, hvle, ha0, haq⟩ := local_facts hP hA.1 hA.2
    have hm'pos : 0 < tpMean lo (hi + s*q/p) p := by rw [hmean]; linarith
    have hqm' : q ≤ tpMean lo (hi + s*q/p) p := by rw [hmean]; linarith
    rw [hdisp] at hΦ ⊢
    obtain ⟨hc2, hna2⟩ := na2_bound hn hq0 hρ (by nlinarith) hΦ
    have hnh : n * (s*q)^2 ≤ 1602*ρ*q := by
      have e : n*(s*q)^2 = (n*s^2*q)*q := by ring
      rw [e]; exact mul_le_mul_of_nonneg_right hns hq
    refine ⟨hm'pos, ?_, ?_⟩
    · have h1 := tp_support (lo := lo) (hi := hi + s*q/p) hp0.le hp1 (by linarith)
      have hD : hi + s*q/p - lo ≤ 2*(hi-q) + 2*(s*q) := by
        have : s*q/p ≤ 2*(s*q) := by
          rw [div_le_iff₀ hp0]; nlinarith
        linarith
      have := local_supp hn hq hρ1 (by linarith) hD ha0.le hh0 hna2 hnh
      calc _ ≤ n * (hi + s*q/p - lo)^2 := mul_le_mul_of_nonneg_left h1 hn.le
        _ ≤ q := this
        _ ≤ _ := hqm'
    · have hv' : tpVar lo (hi + s*q/p) p ≤ 2*(hi-q)^2 + 2*(s*q)^2 := by
        have := aug_var_local hp12 hp1 hlohi hh0; linarith
      exact local_var2 hn hq0 hqm' hv'0 hv' hc2 rfl

end HMm


open scoped BigOperators

namespace HMm
open IdentityTesting39.ExactRadius

/-- shared preliminaries on a prepared family -/
lemma prelim {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε n j : ℝ) (i₀ : ι)
    (lo hi p : ι → ℝ) (hq : ProbabilityVector q) (h8 : 1/8 ≤ q i₀) (h1 : q i₀ < 1) (hn : 0 < n)
    (hnα : 1 ≤ n*(1-q i₀)) (hF : HeadPreparedFamily q ε n j i₀ lo hi p) (hj : 0 < j)
    (hj1 : j ≤ 1/10^14) :
    let T := Finset.univ.erase i₀
    let α := 1 - q i₀
    let ρ := Real.sqrt j
    let V := ∑ i ∈ T, tpVar (lo i) (hi i) (p i)
    let Δ := ∑ i ∈ T, (tpMean (lo i) (hi i) (p i) - q i)
    α = ∑ i ∈ T, q i ∧ 0 < α ∧ α ≤ 7/8 ∧ 0 < ρ ∧ ρ ≤ 1/10^7 ∧ j = ρ^2 ∧
    0 ≤ V ∧ n * V ≤ 2*α*ρ ∧ 0 ≤ Δ ∧ n*Δ^2 ≤ 4*ρ^2 ∧ Δ ≤ 1/64 ∧
    (∀ i ∈ T, n^2 * collisionCost (q i) (tpDisp (q i) (lo i) (hi i) (p i)) ≤ ρ^2) ∧
    (∀ i, 0 ≤ q i) := by
  intro T α ρ V Δ
  obtain ⟨hP, hεe, hM, hC⟩ := hF
  have hqnn : ∀ i, 0 ≤ q i := hq.1
  have hαT : α = ∑ i ∈ T, q i := by
    have := hq.2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at this
    show 1 - q i₀ = _; linarith
  have hα0 : 0 < α := by show 0 < 1 - q i₀; linarith
  have hα78 : α ≤ 7/8 := by show 1 - q i₀ ≤ 7/8; linarith
  have hρ : 0 < ρ := Real.sqrt_pos.2 hj
  have hjρ : j = ρ^2 := (Real.sq_sqrt hj.le).symm
  have hρ1 : ρ ≤ 1/10^7 := by
    have h1 : ρ^2 ≤ (1/10^7)^2 := by rw [← hjρ]; norm_num; norm_num at hj1; linarith
    exact (pow_le_pow_iff_left₀ hρ.le (by norm_num) two_ne_zero).1 h1
  have hmem : ∀ i ∈ T, i ≠ i₀ := fun i hiT => Finset.ne_of_mem_erase hiT
  have hbasic : ∀ i ∈ T, _ := fun i hiT => prep_basic (hqnn i) (hP i (hmem i hiT))
  have hsq : ∑ i ∈ T, q i ^ 2 ≤ α^2 := by
    have : ∀ i ∈ T, q i ^ 2 ≤ q i * α := by
      intro i hiT
      have : q i ≤ α := by
        rw [hαT]; exact Finset.single_le_sum (fun k _ => hqnn k) hiT
      nlinarith [hqnn i]
    calc _ ≤ ∑ i ∈ T, q i * α := Finset.sum_le_sum this
      _ = α^2 := by rw [← Finset.sum_mul, ← hαT]; ring
  have hw0 : ∀ i ∈ T, 0 ≤ tpDisp (q i) (lo i) (hi i) (p i) := by
    intro i hiT; rw [disp_eq]; have := (hbasic i hiT).2.2.2.2.2.2; nlinarith [sq_nonneg (tpMean (lo i) (hi i) (p i) - q i)]
  have hW := sum_w_bound T q (fun i => tpDisp (q i) (lo i) (hi i) (p i)) (fun i _ => hqnn i) hw0
    hα0.le hsq hn hnα hj.le hC
  have hVW : V ≤ ∑ i ∈ T, tpDisp (q i) (lo i) (hi i) (p i) := by
    apply Finset.sum_le_sum; intro i hiT; rw [disp_eq]; nlinarith [sq_nonneg (tpMean (lo i) (hi i) (p i) - q i)]
  have hV0 : 0 ≤ V := Finset.sum_nonneg (fun i hiT => (hbasic i hiT).2.2.2.2.2.2)
  have hsqrt2 : Real.sqrt (2*j) ≤ 3/2*ρ := by
    rw [show 3/2*ρ = Real.sqrt ((3/2*ρ)^2) by rw [Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt; rw [hjρ]; nlinarith [sq_nonneg ρ]
  have hnV : n * V ≤ 2*α*ρ := by
    have h2 : 2*j ≤ ρ/2 := by rw [hjρ]; nlinarith
    have : n*V ≤ α * (Real.sqrt (2*j) + 2*j) := le_trans (mul_le_mul_of_nonneg_left hVW hn.le) hW
    nlinarith
  obtain ⟨hΔ0, hΔn, hΔα⟩ := sum_shift_bound T q (fun i => tpMean (lo i) (hi i) (p i))
    (fun i _ => hqnn i) (fun i hiT => (hbasic i hiT).2.2.2.2.1) hαT hn hnα hj.le
    (by linarith [show (1:ℝ)/10^14 ≤ 1 by norm_num]) (by linarith) hM
  have hΔ64 : Δ ≤ 1/64 := by
    have h1 : Δ^2 ≤ (1/64)^2 := by
      have : 4*j*α ≤ (1/64)^2 := by
        have : 4*j*α ≤ 4*j := by nlinarith
        have : 4*j ≤ 4/10^14 := by linarith
        have : (4:ℝ)/10^14 ≤ (1/64)^2 := by norm_num
        linarith
      exact le_trans hΔα this
    exact (pow_le_pow_iff_left₀ hΔ0 (by norm_num) two_ne_zero).1 h1
  have hCi : ∀ i ∈ T, n^2 * collisionCost (q i) (tpDisp (q i) (lo i) (hi i) (p i)) ≤ ρ^2 := by
    intro i hiT
    rw [← hjρ]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hC
    exact Finset.single_le_sum (f := fun k => collisionCost (q k) (tpDisp (q k) (lo k) (hi k) (p k)))
      (fun k hk => col_nonneg (hw0 k hk)) hiT
  exact ⟨hαT, hα0, hα78, hρ, hρ1, hjρ, hV0, hnV, hΔ0, by rw [← hjρ]; exact hΔn, hΔ64, hCi, hqnn⟩

set_option maxHeartbeats 2000000 in
theorem light_main :
    ∃ K j₁ : ℝ, 0 < K ∧ 0 < j₁ ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε n j : ℝ) (i₀ : ι) (lo hi p : ι → ℝ),
      ProbabilityVector q → Largest q i₀ → 1/8 ≤ q i₀ → q i₀ < 1 → 0 < n → 1 ≤ n*(1-q i₀) →
      0 < ε → HeadPreparedFamily q ε n j i₀ lo hi p → 0 < j → j ≤ j₁ →
      (∀ i, i ≠ i₀ → q i < (1 - q i₀)/40000) →
      ∃ (lo' hi' p' : ι → ℝ) (A : Finset ι), HeadAugmentedFamily q ε n K j i₀ lo' hi' p' A := by
  refine ⟨10^9, 1/10^14, by norm_num, by norm_num, ?_⟩
  intro ι _ _ q ε n j i₀ lo hi p hq hL h8 h1 hn hnα hε hF hj hj1 hlight
  obtain ⟨hαT, hα0, hα78, hρ, hρ1, hjρ, hV0, hnV, hΔ0, hΔn, hΔ64, hCi, hqnn⟩ :=
    prelim q ε n j i₀ lo hi p hq h8 h1 hn hnα hF hj hj1
  obtain ⟨hP, hεe, hM, hC⟩ := hF
  set T := Finset.univ.erase i₀ with hTdef
  set α := 1 - q i₀ with hαdef
  set ρ := Real.sqrt j with hρdef
  set V := ∑ i ∈ T, tpVar (lo i) (hi i) (p i) with hVdef
  set Δ := ∑ i ∈ T, (tpMean (lo i) (hi i) (p i) - q i) with hΔdef
  have hmem : ∀ i ∈ T, i ≠ i₀ := fun i hiT => Finset.ne_of_mem_erase hiT
  have hsq : ∑ i ∈ T, q i ^ 2 ≤ α^2/40000 := by
    have : ∀ i ∈ T, q i ^ 2 ≤ q i * (α/40000) := by
      intro i hiT
      have := hlight i (hmem i hiT)
      calc q i ^ 2 = q i * q i := sq _
        _ ≤ q i * (α/40000) := mul_le_mul_of_nonneg_left this.le (hqnn i)
    calc _ ≤ ∑ i ∈ T, q i * (α/40000) := Finset.sum_le_sum this
      _ = α^2/40000 := by rw [← Finset.sum_mul, ← hαT]; ring
  -- the augmentation size
  set t := Real.sqrt (α*ρ/n) with htdef
  have ht2 : t^2 = α*ρ/n := Real.sq_sqrt (by positivity)
  have ht0 : 0 < t := Real.sqrt_pos.2 (by positivity)
  set δ := 20 * Real.sqrt V + t with hδdef
  have hsV : Real.sqrt V ^ 2 = V := Real.sq_sqrt hV0
  have hρρ : ρ^2 ≤ ρ := by rw [sq]; exact mul_le_of_le_one_right hρ.le (by linarith)
  have hαρ : α*ρ ≤ ρ := mul_le_of_le_one_left hρ.le (by linarith)
  have hδ0 : 0 < δ := by have := Real.sqrt_nonneg V; linarith
  have hδV : 400*V ≤ δ^2 := by
    have h20 : 20*Real.sqrt V ≤ δ := by linarith
    have := pow_le_pow_left₀ (by positivity) h20 2
    rw [mul_pow, hsV] at this; linarith
  have hnδ : n*δ^2 ≤ 1602*α*ρ := by
    have h1 : δ^2 ≤ 800*V + 2*t^2 := by
      have hx := sq_nonneg (20*Real.sqrt V - t)
      have e1 : δ^2 = 400*(Real.sqrt V)^2 + 40*Real.sqrt V*t + t^2 := by rw [hδdef]; ring
      have e2 : (20*Real.sqrt V - t)^2 = 400*(Real.sqrt V)^2 - 40*Real.sqrt V*t + t^2 := by ring
      rw [hsV] at e1 e2; linarith
    have h2 : n*(2*t^2) = 2*α*ρ := by rw [ht2]; field_simp
    have h3 := mul_le_mul_of_nonneg_left h1 hn.le
    have e : n*(800*V + 2*t^2) = 800*(n*V) + n*(2*t^2) := by ring
    linarith
  set s := δ/α with hsdef
  have hs0 : 0 ≤ s := div_nonneg hδ0.le hα0.le
  have hsα : s*α = δ := by rw [hsdef]; field_simp
  have hns_α : n*s^2*α ≤ 1602*ρ := by
    have : n*s^2*α = n*δ^2/α := by rw [hsdef]; field_simp
    rw [this, div_le_iff₀ hα0]; linarith
  have hs2 : s^2 ≤ 1602*ρ := by
    have : s^2 ≤ n*s^2*α := by
      have e : n*s^2*α = s^2*(n*α) := by ring
      rw [e]; exact le_mul_of_one_le_right (sq_nonneg s) hnα
    linarith
  have hs1 : s ≤ 1/2 := by
    have : s^2 ≤ (1/2)^2 := by linarith
    exact (pow_le_pow_iff_left₀ hs0 (by norm_num) two_ne_zero).1 this
  have hqα : ∀ i ∈ T, q i ≤ α := by
    intro i hiT; rw [hαT]; exact Finset.single_le_sum (fun k _ => hqnn k) hiT
  have hns : ∀ i ∈ T, n*s^2*q i ≤ 1602*ρ := by
    intro i hiT
    have : n*s^2*q i ≤ n*s^2*α := mul_le_mul_of_nonneg_left (hqα i hiT) (by positivity)
    linarith
  have hco := fun i (hiT : i ∈ T) =>
    light_coord (hqnn i) (hP i (hmem i hiT)) hs0 hs1 hn hρ hρ1 (hCi i hiT) (hns i hiT)
  set hi' : ι → ℝ := fun i => hi i + s * q i / p i with hi'def
  set A := T.filter (fun i => 0 < lo i ∧ p i < 1) with hAdef
  have hAT : A ⊆ T := Finset.filter_subset _ _
  have hsumq : ∑ i ∈ T, s * q i = δ := by rw [← Finset.mul_sum, ← hαT, hsα]
  -- mean and excess sums
  have hmeanS : ∑ i ∈ T, tpMean (lo i) (hi' i) (p i) = α + Δ + δ := by
    rw [Finset.sum_congr rfl (fun i hiT => (hco i hiT).1), Finset.sum_add_distrib, hsumq]
    have : ∑ i ∈ T, tpMean (lo i) (hi i) (p i) = Δ + α := by
      rw [hΔdef, Finset.sum_sub_distrib, ← hαT]; ring
    rw [this]; ring
  have hexcS : ∑ i ∈ T, tpExcess (q i) (lo i) (hi' i) (p i) =
      ∑ i ∈ T, tpExcess (q i) (lo i) (hi i) (p i) + δ := by
    rw [Finset.sum_congr rfl (fun i hiT => (hco i hiT).2.1), Finset.sum_add_distrib, hsumq]
  have hvS : ∑ i ∈ T, tpVar (lo i) (hi' i) (p i) ≤ 9/4*V + δ^2/20000 := by
    have h1 : ∑ i ∈ T, tpVar (lo i) (hi' i) (p i) ≤ ∑ i ∈ T, (9/4 * tpVar (lo i) (hi i) (p i) + 2*(s*q i)^2) :=
      Finset.sum_le_sum (fun i hiT => (hco i hiT).2.2.2.2.1)
    have h2 : ∑ i ∈ T, (9/4 * tpVar (lo i) (hi i) (p i) + 2*(s*q i)^2) = 9/4*V + 2*s^2*∑ i ∈ T, q i^2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.mul_sum (a := 2*s^2)]
      congr 1; exact Finset.sum_congr rfl (fun i _ => by ring)
    have h3 : 2*s^2*∑ i ∈ T, q i^2 ≤ δ^2/20000 := by
      have : 2*s^2*∑ i ∈ T, q i^2 ≤ 2*s^2*(α^2/40000) := mul_le_mul_of_nonneg_left hsq (by positivity)
      have e : 2*s^2*(α^2/40000) = δ^2/20000 := by rw [← hsα]; ring
      linarith
    linarith
  have hδ64 : δ ≤ 1/64 := by
    have : δ^2 ≤ (1/64)^2 := by
      have h1 : δ^2 = s^2*α^2 := by rw [← hsα]; ring
      have h2 : s^2*α^2 ≤ s^2 := mul_le_of_le_one_right (sq_nonneg s) (pow_le_one₀ hα0.le (by linarith))
      have : 1602*ρ ≤ (1/64)^2 := by linarith
      linarith
    exact (pow_le_pow_iff_left₀ hδ0.le (by norm_num) two_ne_zero).1 this
  refine ⟨lo, hi', p, A, hAT, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hne
    exact (hco i (Finset.mem_erase.2 ⟨hne, Finset.mem_univ i⟩)).2.2.1
  · intro i hiA
    obtain ⟨hiT, hloc⟩ := Finset.mem_filter.1 hiA
    obtain ⟨a1, a2, _⟩ := (hco i hiT).2.2.2.2.2.2.2 hloc
    exact ⟨a1, a2⟩
  · -- chi-square part
    have h1 : n^2 * ∑ i ∈ A, (tpVar (lo i) (hi' i) (p i))^2 / (tpMean (lo i) (hi' i) (p i))^2 ≤
        ∑ i ∈ A, (16 * (n^2 * collisionCost (q i) (tpDisp (q i) (lo i) (hi i) (p i))) + 8*n^2*s^4*q i^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro i hiA
      obtain ⟨hiT, hloc⟩ := Finset.mem_filter.1 hiA
      have := ((hco i hiT).2.2.2.2.2.2.2 hloc).2.2
      rw [mul_div_assoc'] ; exact this
    have h2 : ∑ i ∈ A, (16 * (n^2 * collisionCost (q i) (tpDisp (q i) (lo i) (hi i) (p i))) + 8*n^2*s^4*q i^2)
        = 16 * (n^2 * ∑ i ∈ A, collisionCost (q i) (tpDisp (q i) (lo i) (hi i) (p i))) +
          8*n^2*s^4*∑ i ∈ A, q i^2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have hw0 : ∀ i ∈ T, 0 ≤ collisionCost (q i) (tpDisp (q i) (lo i) (hi i) (p i)) := by
      intro i hiT; apply col_nonneg; rw [disp_eq]
      have := (prep_basic (hqnn i) (hP i (hmem i hiT))).2.2.2.2.2.2
      positivity
    have h3 : n^2 * ∑ i ∈ A, collisionCost (q i) (tpDisp (q i) (lo i) (hi i) (p i)) ≤ ρ^2 := by
      rw [← hjρ]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hC
      exact Finset.sum_le_sum_of_subset_of_nonneg hAT (fun i hiT _ => hw0 i hiT)
    have h4 : ∑ i ∈ A, q i^2 ≤ α^2 := by
      have := Finset.sum_le_sum_of_subset_of_nonneg hAT (fun i _ _ => sq_nonneg (q i))
      have : α^2/40000 ≤ α^2 := by linarith [sq_nonneg α]
      linarith
    have h5 : 8*n^2*s^4*∑ i ∈ A, q i^2 ≤ 8*(1602*ρ)^2 := by
      have : 8*n^2*s^4*∑ i ∈ A, q i^2 ≤ 8*n^2*s^4*α^2 := mul_le_mul_of_nonneg_left h4 (by positivity)
      have e : 8*n^2*s^4*α^2 = 8*(n*s^2*α)^2 := by ring
      have : (n*s^2*α)^2 ≤ (1602*ρ)^2 := pow_le_pow_left₀ (by positivity) hns_α 2
      linarith
    have e : (1602*ρ)^2 = 2566404*ρ^2 := by ring
    rw [hjρ]; linarith [sq_nonneg ρ]
  · -- TV part over non-local coordinates
    have h1 : ∑ i ∈ T \ A, tpVar (lo i) (hi' i) (p i) ≤
        ∑ i ∈ T \ A, 9/2 * collisionCost (q i) (tpDisp (q i) (lo i) (hi i) (p i)) := by
      apply Finset.sum_le_sum; intro i hiTA
      obtain ⟨hiT, hiA⟩ := Finset.mem_sdiff.1 hiTA
      have hloc : ¬ (0 < lo i ∧ p i < 1) := fun h => hiA (Finset.mem_filter.2 ⟨hiT, h⟩)
      exact (hco i hiT).2.2.2.2.2.2.1 hloc
    have hw0 : ∀ i ∈ T, 0 ≤ collisionCost (q i) (tpDisp (q i) (lo i) (hi i) (p i)) := by
      intro i hiT; apply col_nonneg; rw [disp_eq]
      have := (prep_basic (hqnn i) (hP i (hmem i hiT))).2.2.2.2.2.2
      positivity
    have h2 : ∑ i ∈ T \ A, collisionCost (q i) (tpDisp (q i) (lo i) (hi i) (p i)) ≤
        ∑ i ∈ T, collisionCost (q i) (tpDisp (q i) (lo i) (hi i) (p i)) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun i hiT _ => hw0 i hiT)
    rw [← Finset.mul_sum] at h1
    have h3 : n^2 * ∑ i ∈ T \ A, tpVar (lo i) (hi' i) (p i) ≤ 9/2*ρ^2 := by
      rw [← hjρ]
      have := mul_le_mul_of_nonneg_left (le_trans h1 (mul_le_mul_of_nonneg_left h2 (by norm_num))) (sq_nonneg n)
      have e : n^2*(9/2*∑ i ∈ T, collisionCost (q i) (tpDisp (q i) (lo i) (hi i) (p i))) =
        9/2*(n^2*∑ i ∈ T, collisionCost (q i) (tpDisp (q i) (lo i) (hi i) (p i))) := by ring
      linarith
    have : 9/2*ρ^2 ≤ 10^9 * ρ := by linarith
    linarith
  · rw [hexcS]; linarith
  · -- margin
    have hxv : ∑ i ∈ T, tpExcessVar (q i) (lo i) (hi' i) (p i) ≤ ∑ i ∈ T, tpVar (lo i) (hi' i) (p i) := by
      apply Finset.sum_le_sum; intro i hiT
      have := (hco i hiT).2.2.1
      exact xvar_le_var this.2.2.1 this.2.2.2
    rw [hexcS]
    have hgap : δ ≤ ∑ i ∈ T, tpExcess (q i) (lo i) (hi i) (p i) + δ - ε := by linarith
    have : δ^2 ≤ (∑ i ∈ T, tpExcess (q i) (lo i) (hi i) (p i) + δ - ε)^2 :=
      pow_le_pow_left₀ hδ0.le hgap 2
    linarith
  · rw [hmeanS]; linarith
  · have : n * ∑ i ∈ T, tpVar (lo i) (hi' i) (p i) ≤ n*(9/4*V + δ^2/20000) :=
      mul_le_mul_of_nonneg_left hvS hn.le
    have : n*(9/4*V + δ^2/20000) ≤ 10^9 * ρ := by
      have e : n*(9/4*V + δ^2/20000) = 9/4*(n*V) + (n*δ^2)/20000 := by ring
      rw [e]; linarith
    linarith
  · -- Hellinger to the reference
    have hq0 : 0 < q i₀ := by linarith
    have hhead : (Real.sqrt (1 - (α + Δ + δ)) - Real.sqrt (q i₀))^2 ≤ 8*(Δ+δ)^2 := by
      refine le_trans (hell_head hq0 (by linarith)) ?_
      have e : 1 - (α + Δ + δ) - q i₀ = -(Δ+δ) := by rw [hαdef]; ring
      rw [e, neg_sq, div_le_iff₀ hq0]
      have h := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ 8*q i₀ by linarith) (sq_nonneg (Δ+δ))
      linarith
    have htail : ∑ i ∈ T, (Real.sqrt (tpMean (lo i) (hi' i) (p i)) - Real.sqrt (q i))^2 ≤
        2 * ∑ i ∈ T, triangularCost (q i) (tpMean (lo i) (hi i) (p i)) + s^2*α := by
      rw [Finset.mul_sum, hαT, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun i hiT => (hco i hiT).2.2.2.2.2.1)
    have hfin : n*(8*(Δ+δ)^2) + n*(2 * ∑ i ∈ T, triangularCost (q i) (tpMean (lo i) (hi i) (p i)) + s^2*α) ≤ 10^9*ρ := by
      have hsq2 : (Δ+δ)^2 ≤ 2*Δ^2 + 2*δ^2 := by
        have := sq_nonneg (Δ - δ)
        have e1 : (Δ+δ)^2 = Δ^2 + 2*Δ*δ + δ^2 := by ring
        have e2 : (Δ-δ)^2 = Δ^2 - 2*Δ*δ + δ^2 := by ring
        linarith
      have e1 : n*(8*(Δ+δ)^2) ≤ 16*(n*Δ^2) + 16*(n*δ^2) := by
        have := mul_le_mul_of_nonneg_left hsq2 (show (0:ℝ) ≤ 8*n by linarith)
        have e : 8*n*(2*Δ^2 + 2*δ^2) = 16*(n*Δ^2) + 16*(n*δ^2) := by ring
        have e' : 8*n*(Δ+δ)^2 = n*(8*(Δ+δ)^2) := by ring
        linarith
      have e2 : n*(2 * ∑ i ∈ T, triangularCost (q i) (tpMean (lo i) (hi i) (p i)) + s^2*α) ≤ 2*ρ^2 + 1602*ρ := by
        have : n*(2 * ∑ i ∈ T, triangularCost (q i) (tpMean (lo i) (hi i) (p i)) + s^2*α) =
          2*(n*∑ i ∈ T, triangularCost (q i) (tpMean (lo i) (hi i) (p i))) + n*s^2*α := by ring
        rw [this, ← hjρ]; linarith
      linarith
    calc n * ∑ i, (Real.sqrt (if i = i₀ then 1 - ∑ k ∈ Finset.univ.erase i₀, tpMean (lo k) (hi' k) (p k)
            else tpMean (lo i) (hi' i) (p i)) - Real.sqrt (q i))^2
        = n * ((Real.sqrt (1 - (α + Δ + δ)) - Real.sqrt (q i₀))^2 +
          ∑ i ∈ T, (Real.sqrt (tpMean (lo i) (hi' i) (p i)) - Real.sqrt (q i))^2) := by
          congr 1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), if_pos rfl]
          congr 1
          · rw [show ∑ k ∈ Finset.univ.erase i₀, tpMean (lo k) (hi' k) (p k) = α + Δ + δ from hmeanS]
          · exact Finset.sum_congr rfl (fun i hiT => by rw [if_neg (Finset.ne_of_mem_erase hiT)])
      _ ≤ n*(8*(Δ+δ)^2) + n*(2 * ∑ i ∈ T, triangularCost (q i) (tpMean (lo i) (hi i) (p i)) + s^2*α) := by
          rw [mul_add]
          exact add_le_add (mul_le_mul_of_nonneg_left hhead hn.le) (mul_le_mul_of_nonneg_left htail hn.le)
      _ ≤ 10^9*ρ := hfin

end HMm


open IdentityTesting39.ExactRadius in
theorem solution :
    ∃ K j₁ : ℝ, 0 < K ∧ 0 < j₁ ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε n j : ℝ) (i₀ : ι) (lo hi p : ι → ℝ),
      ProbabilityVector q → Largest q i₀ → 1/8 ≤ q i₀ → q i₀ < 1 → 0 < n → 1 ≤ n*(1-q i₀) →
      0 < ε → HeadPreparedFamily q ε n j i₀ lo hi p → 0 < j → j ≤ j₁ →
      (∀ i, i ≠ i₀ → q i < (1 - q i₀)/40000) →
      ∃ (lo' hi' p' : ι → ℝ) (A : Finset ι), HeadAugmentedFamily q ε n K j i₀ lo' hi' p' A := HMm.light_main
