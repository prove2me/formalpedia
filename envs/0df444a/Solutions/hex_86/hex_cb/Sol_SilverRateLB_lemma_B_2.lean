-- Prove2me | solution 1 for SilverRateLB.lemma_B_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:25:18.295006+00:00
-- url     : https://prove2.me/submissions/d7f9cdbb-8aab-42e4-a94c-053a388360d9

import Mathlib
import Definitions.hex_af.hex_4c.Def_SilverRateLB_pSil

open Real Set

lemma slbB2_hasDerivAt_add {s e : ℝ} (he : 0 < 1 + e) :
    HasDerivAt (fun t : ℝ => (1 + t) ^ s) (s * (1 + e) ^ (s - 1)) e := by
  have := ((hasDerivAt_id' e).const_add 1).rpow_const (p := s) (Or.inl he.ne')
  convert this using 1
  ring

lemma slbB2_hasDerivAt_sub {s e : ℝ} (he : 0 < 1 - e) :
    HasDerivAt (fun t : ℝ => (1 - t) ^ s) (-(s * (1 - e) ^ (s - 1))) e := by
  have := ((hasDerivAt_id' e).const_sub 1).rpow_const (p := s) (Or.inl he.ne')
  convert this using 1
  ring

/-- `e ↦ (1+e)^s + (1-e)^s` is monotone on `(0,1)` for `s < 0`. -/
lemma slbB2_h_mono {s : ℝ} (hs : s < 0) :
    MonotoneOn (fun e : ℝ => (1 + e) ^ s + (1 - e) ^ s) (Ioo 0 1) := by
  have hd : ∀ e ∈ Ioo (0:ℝ) 1, HasDerivAt (fun e : ℝ => (1 + e) ^ s + (1 - e) ^ s)
      (s * (1 + e) ^ (s - 1) + -(s * (1 - e) ^ (s - 1))) e := fun e he =>
    (slbB2_hasDerivAt_add (by linarith [he.1])).add (slbB2_hasDerivAt_sub (by linarith [he.2]))
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 1)
    (f' := fun e => s * (1 + e) ^ (s - 1) + -(s * (1 - e) ^ (s - 1)))
    (fun e he => (hd e he).continuousAt.continuousWithinAt) (fun e he => ?_) (fun e he => ?_)
  · rw [interior_Ioo] at he
    exact (hd e he).hasDerivWithinAt
  · rw [interior_Ioo] at he
    have h1 : (1 + e) ^ (s - 1) ≤ (1 - e) ^ (s - 1) :=
      rpow_le_rpow_of_nonpos (by linarith [he.2]) (by linarith [he.1]) (by linarith)
    nlinarith

/-- `Dd(e) = (1+e)^r - (1-e)^r` is convex on `[0,1)` for `0 < r < 1`. -/
lemma slbB2_Dd_convex {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ConvexOn ℝ (Ico 0 1) (fun e : ℝ => (1 + e) ^ r - (1 - e) ^ r) := by
  have hd : ∀ e ∈ Ioo (-1:ℝ) 1, HasDerivAt (fun e : ℝ => (1 + e) ^ r - (1 - e) ^ r)
      (r * (1 + e) ^ (r - 1) - -(r * (1 - e) ^ (r - 1))) e := fun e he =>
    (slbB2_hasDerivAt_add (by linarith [he.1])).sub (slbB2_hasDerivAt_sub (by linarith [he.2]))
  have hsub : Ico (0:ℝ) 1 ⊆ Ioo (-1) 1 := fun e he => ⟨by linarith [he.1], he.2⟩
  refine MonotoneOn.convexOn_of_deriv (convex_Ico 0 1)
    (fun e he => (hd e (hsub he)).continuousAt.continuousWithinAt)
    (fun e he => (hd e (hsub (interior_subset he))).differentiableAt.differentiableWithinAt) ?_
  rw [interior_Ico]
  intro a ha b hb hab
  rw [(hd a ⟨by linarith [ha.1], ha.2⟩).deriv, (hd b ⟨by linarith [hb.1], hb.2⟩).deriv]
  have := slbB2_h_mono (s := r - 1) (by linarith) ha hb hab
  simp only at this
  nlinarith

/-- The key one-variable inequality: `(1+e)^p + (1-e)^p ≤ 2 + (2^p - 2) e²` on `[0,1]`. -/
lemma slbB2_phi {p e : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    (1 + e) ^ p + (1 - e) ^ p ≤ 2 + ((2:ℝ) ^ p - 2) * e ^ 2 := by
  set K := (2:ℝ) ^ p - 2
  set φ : ℝ → ℝ := fun t => 2 + K * t ^ 2 - (1 + t) ^ p - (1 - t) ^ p with hφ
  set r := p - 1
  have hφ0 : φ 0 = 0 := by simp [φ]; norm_num
  have hφ1 : φ 1 = 0 := by
    simp only [φ, K]; rw [show (1:ℝ) - 1 = 0 by norm_num, zero_rpow (by linarith)]; norm_num
  have hcont : ContinuousOn φ (Icc 0 1) := by
    refine ContinuousOn.sub (ContinuousOn.sub (by fun_prop) ?_) ?_
    · exact (continuousOn_const.add continuousOn_id).rpow_const (fun _ _ => Or.inr (by linarith))
    · exact (continuousOn_const.sub continuousOn_id).rpow_const (fun _ _ => Or.inr (by linarith))
  have hder : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt φ
      (K * (2 * t) - p * (1 + t) ^ r - -(p * (1 - t) ^ r)) t := by
    intro t ht
    have h1 := slbB2_hasDerivAt_add (s := p) (e := t) (by linarith [ht.1])
    have h2 := slbB2_hasDerivAt_sub (s := p) (e := t) (by linarith [ht.2])
    have h0 : HasDerivAt (fun t : ℝ => 2 + K * t ^ 2) (K * (2 * t)) t := by
      have := ((hasDerivAt_pow 2 t).const_mul K).const_add 2
      exact this.congr_deriv (by norm_num)
    exact (h0.sub h1).sub h2
  have hDmono : ∀ a b : ℝ, a ∈ Ioo (0:ℝ) 1 → b ∈ Ioo (0:ℝ) 1 → a ≤ b →
      ((1 + a) ^ r - (1 - a) ^ r) / a ≤ ((1 + b) ^ r - (1 - b) ^ r) / b := by
    intro a b ha hb hab
    have := (slbB2_Dd_convex (r := r) (by simp [r]; linarith) (by simp [r]; linarith)).secant_mono
      (a := 0) (x := a) (y := b) ⟨le_refl _, by norm_num⟩ ⟨ha.1.le, ha.2⟩ ⟨hb.1.le, hb.2⟩
      ha.1.ne' hb.1.ne' hab
    simpa using this
  by_contra hcon
  have hneg : φ e < 0 := by simp only [φ]; linarith
  have he0' : 0 < e := by
    rcases he0.lt_or_eq with h | h
    · exact h
    · subst h; rw [hφ0] at hneg; exact absurd hneg (lt_irrefl 0)
  have he1' : e < 1 := by
    rcases he1.lt_or_eq with h | h
    · exact h
    · subst h; rw [hφ1] at hneg; exact absurd hneg (lt_irrefl 0)
  obtain ⟨ξ1, hξ1, hslope1⟩ := exists_hasDerivAt_eq_slope φ _ he0'
    (hcont.mono (Icc_subset_Icc le_rfl he1)) (fun t ht => hder t ⟨ht.1, ht.2.trans he1'⟩)
  obtain ⟨ξ2, hξ2, hslope2⟩ := exists_hasDerivAt_eq_slope φ _ he1'
    (hcont.mono (Icc_subset_Icc he0 le_rfl)) (fun t ht => hder t ⟨he0'.trans ht.1, ht.2⟩)
  rw [hφ0] at hslope1
  rw [hφ1] at hslope2
  have hm1 : K * (2 * ξ1) - p * (1 + ξ1) ^ r - -(p * (1 - ξ1) ^ r) < 0 := by
    rw [hslope1]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hm2 : 0 < K * (2 * ξ2) - p * (1 + ξ2) ^ r - -(p * (1 - ξ2) ^ r) := by
    rw [hslope2]; exact div_pos (by linarith) (by linarith)
  have hξ1' : ξ1 ∈ Ioo (0:ℝ) 1 := ⟨hξ1.1, hξ1.2.trans he1'⟩
  have hξ2' : ξ2 ∈ Ioo (0:ℝ) 1 := ⟨he0'.trans hξ2.1, hξ2.2⟩
  have hmono := hDmono ξ1 ξ2 hξ1' hξ2' (hξ1.2.trans hξ2.1).le
  rw [div_le_div_iff₀ hξ1'.1 hξ2'.1] at hmono
  have hp0 : 0 < p := by linarith
  nlinarith [hξ1'.1, hξ2'.1, mul_pos hξ1'.1 hξ2'.1]

/-- `f(z) = z^p + w^p + c (z w)^p ≤ 1` for `z + w = 1`, `z ≤ w`, once `c ≤ 4^p − 2^{p+1}`. -/
lemma slbB2_key_le {p c z w : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hc0 : 0 ≤ c)
    (hc : c ≤ (2:ℝ) ^ p * (2:ℝ) ^ p - 2 * (2:ℝ) ^ p)
    (hz : 0 ≤ z) (hzw : z ≤ w) (hsum : z + w = 1) :
    z ^ p + w ^ p + c * (z * w) ^ p ≤ 1 := by
  set e := w - z with he
  have he0 : 0 ≤ e := by linarith
  have he1 : e ≤ 1 := by linarith
  have hzE : z = (1 - e) / 2 := by linarith
  have hwE : w = (1 + e) / 2 := by linarith
  set q := (2:ℝ) ^ p with hq
  have hq2 : 2 < q := by
    have := rpow_lt_rpow_of_exponent_lt (x := (2:ℝ)) (by norm_num) hp1
    simpa [hq] using this
  set A := (1 - e) ^ p
  set B := (1 + e) ^ p
  have hA : 0 ≤ A := rpow_nonneg (by linarith) _
  have hB : 0 ≤ B := rpow_nonneg (by linarith) _
  have hzp : z ^ p = A / q := by rw [hzE, div_rpow (by linarith) (by norm_num)]
  have hwp : w ^ p = B / q := by rw [hwE, div_rpow (by linarith) (by norm_num)]
  have hzwp : (z * w) ^ p = A * B / q ^ 2 := by
    rw [mul_rpow hz (by linarith), hzp, hwp]; ring
  have hAB : A * B ≤ 1 - e ^ 2 := by
    have h1 : A * B = (1 - e ^ 2) ^ p := by
      rw [← mul_rpow (by linarith) (by linarith)]; ring_nf
    rw [h1]
    have h2 : (1 - e ^ 2) ^ p ≤ (1 - e ^ 2) ^ (1:ℝ) :=
      rpow_le_rpow_of_exponent_ge' (by nlinarith) (by nlinarith) (by norm_num) hp1.le
    simpa using h2
  have hphi : B + A ≤ 2 + (q - 2) * e ^ 2 := slbB2_phi hp1 hp2 he0 he1
  rw [hzp, hwp, hzwp]
  have hq0 : 0 < q := by linarith
  have hfrac : A / q + B / q + c * (A * B / q ^ 2) = ((B + A) * q + c * (A * B)) / q ^ 2 := by
    field_simp; ring
  rw [hfrac, div_le_one (by positivity)]
  have hcAB : c * (A * B) ≤ (q * q - 2 * q) * (1 - e ^ 2) :=
    mul_le_mul hc hAB (by positivity) (by nlinarith)
  nlinarith

lemma slbB2_key {p c z w : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hc0 : 0 ≤ c)
    (hc : c ≤ (2:ℝ) ^ p * (2:ℝ) ^ p - 2 * (2:ℝ) ^ p)
    (hz : 0 ≤ z) (hw : 0 ≤ w) (hsum : z + w = 1) :
    z ^ p + w ^ p + c * (z * w) ^ p ≤ 1 := by
  rcases le_total z w with h | h
  · exact slbB2_key_le hp1 hp2 hc0 hc hz h hsum
  · have := slbB2_key_le hp1 hp2 hc0 hc hw h (by linarith)
    rw [mul_comm z w]; linarith

lemma slbB2_c_bound {p c : ℝ} (hc1 : 1 < c) (hp1 : SilverRateLB.pSil + c - 1 ≤ p) :
    c ≤ (2:ℝ) ^ p * (2:ℝ) ^ p - 2 * (2:ℝ) ^ p := by
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs1 : 1 < Real.sqrt 2 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hq0 : (2:ℝ) ^ SilverRateLB.pSil = 1 + Real.sqrt 2 := by
    unfold SilverRateLB.pSil; rw [rpow_logb (by norm_num) (by norm_num) (by positivity)]
  set δ := p - SilverRateLB.pSil
  have hδ : c - 1 ≤ δ := by simp only [δ]; linarith
  have hsplit : (2:ℝ) ^ p = (1 + Real.sqrt 2) * (2:ℝ) ^ δ := by
    rw [← hq0, ← rpow_add (by norm_num)]; congr 1; simp only [δ]; ring
  have hexp : 1 + δ * Real.log 2 ≤ (2:ℝ) ^ δ := by
    rw [rpow_def_of_pos (by norm_num)]; linarith [add_one_le_exp (Real.log 2 * δ)]
  have hl : 1 / 2 < Real.log 2 := by linarith [log_two_gt_d9]
  set q := (2:ℝ) ^ p
  have hqlb : (1 + Real.sqrt 2) * (1 + δ / 2) ≤ q := by
    rw [hsplit]; apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
  have hfac : q * q - 2 * q - 1 = (q - (1 + Real.sqrt 2)) * (q + Real.sqrt 2 - 1) := by
    nlinarith
  have h1 : (1 + Real.sqrt 2) * (δ / 2) ≤ q - (1 + Real.sqrt 2) := by nlinarith
  have h2 : 2 * Real.sqrt 2 ≤ q + Real.sqrt 2 - 1 := by nlinarith
  have hδ0 : 0 ≤ δ := by linarith
  have : δ ≤ q * q - 2 * q - 1 := by
    rw [hfac]; nlinarith [mul_le_mul h1 h2 (by positivity) (by nlinarith)]
  linarith

theorem solution (a c p : ℝ) (ha : 2 ≤ a) (hc1 : 1 < c) (hc2 : c ≤ 2)
    (hp1 : SilverRateLB.pSil + c - 1 ≤ p) (hp2 : p ≤ 3 / 2) (x y B W : ℝ) (hx : a ≤ x) (hy : a ≤ y)
    (hB : 0 < B) (hW : W = x + y + B - (a - 2)) (hWB : W * B = c * x * y) :
    W ^ (1 / p) ≤ x ^ (1 / p) + y ^ (1 / p) := by
  have hpS : 1 < SilverRateLB.pSil := by
    unfold SilverRateLB.pSil
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
    have : 1 < Real.sqrt 2 := by
      rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    norm_num; linarith
  have hpg : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hW0 : 0 < W := by rw [hW]; linarith
  set u := x ^ (1 / p) with hu
  set v := y ^ (1 / p) with hv
  have hu0 : 0 < u := rpow_pos_of_pos hx0 _
  have hv0 : 0 < v := rpow_pos_of_pos hy0 _
  set S := u + v
  have hS0 : 0 < S := by positivity
  have hxu : x = u ^ p := by
    rw [hu, one_div, rpow_inv_rpow hx0.le hp0.ne']
  have hyv : y = v ^ p := by
    rw [hv, one_div, rpow_inv_rpow hy0.le hp0.ne']
  set M := S ^ p
  have hM0 : 0 < M := rpow_pos_of_pos hS0 _
  set z := u / S
  set w := v / S
  have hzw : z + w = 1 := by simp only [z, w]; rw [← add_div]; exact div_self hS0.ne'
  have hkey := slbB2_key (c := c) hpg (by linarith) (by linarith) (slbB2_c_bound hc1 hp1)
    (z := z) (w := w) (by positivity) (by positivity) hzw
  have hxz : x = z ^ p * M := by
    rw [hxu, ← mul_rpow (by positivity) hS0.le]; congr 1; simp only [z]; field_simp
  have hyw : y = w ^ p * M := by
    rw [hyv, ← mul_rpow (by positivity) hS0.le]; congr 1; simp only [w]; field_simp
  have hzwp : (z * w) ^ p = z ^ p * w ^ p := mul_rpow (by positivity) (by positivity)
  have hψM : 0 ≤ M * M - (x + y) * M - c * x * y := by
    have : M * M - (x + y) * M - c * x * y = M * M * (1 - (z ^ p + w ^ p + c * (z * w) ^ p)) := by
      rw [hzwp, hxz, hyw]; ring
    rw [this]; exact mul_nonneg (by positivity) (by linarith)
  have hψW : W * W - (x + y) * W - c * x * y ≤ 0 := by
    have hBe : B = W - x - y + (a - 2) := by linarith
    rw [hBe] at hWB; nlinarith
  have hWM : W ≤ M := by
    by_contra h
    replace h := not_le.mp h
    have hMxy : x + y < M := by nlinarith [mul_pos hx0 hy0]
    nlinarith
  calc W ^ (1 / p) ≤ M ^ (1 / p) := rpow_le_rpow hW0.le hWM (by positivity)
    _ = S := by simp only [M]; rw [one_div, rpow_rpow_inv hS0.le hp0.ne']
