-- Prove2me | solution 1 for TolProdTest.theorem_3_8_copies
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:54:39.176102+00:00
-- url     : https://prove2.me/submissions/e386c0b5-7c93-4ba2-9eda-cd9f97709260

import Mathlib
import Definitions.hex_a3.hex_dd.Def_TolProdTest_protoT

set_option autoImplicit false



open TolProdTest

/-- `x^k − z^k ≥ (x − z) x^k` for `0 ≤ z ≤ x ≤ 1` and `k ≥ 1`. -/
private lemma pow_sub_pow_ge (x z : ℝ) (hz : 0 ≤ z) (hzx : z ≤ x) (hx1 : x ≤ 1) (k : ℕ)
    (hk : 1 ≤ k) : (x - z) * x ^ k ≤ x ^ k - z ^ k := by
  have hx0 : 0 ≤ x := hz.trans hzx
  rw [← geom_sum₂_mul x z k]
  have hterm : x ^ (k - 1) ≤ ∑ i ∈ Finset.range k, x ^ i * z ^ (k - 1 - i) := by
    have hmem : k - 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    have := Finset.single_le_sum (f := fun i => x ^ i * z ^ (k - 1 - i))
      (fun i _ => mul_nonneg (pow_nonneg hx0 _) (pow_nonneg hz _)) hmem
    simpa using this
  have hpow : x ^ k ≤ x ^ (k - 1) := pow_le_pow_of_le_one hx0 hx1 (by omega)
  have hxz : 0 ≤ x - z := by linarith
  have := mul_le_mul_of_nonneg_left (hpow.trans hterm) hxz
  linarith [this, show (∑ i ∈ Finset.range k, x ^ i * z ^ (k - 1 - i)) * (x - z) =
    (x - z) * ∑ i ∈ Finset.range k, x ^ i * z ^ (k - 1 - i) from mul_comm _ _]

set_option maxHeartbeats 1000000 in
/-- The real-analysis core: the bound for opaque parameters satisfying the defining relations. -/
private lemma core (a b δ : ℝ) (hb : 0 ≤ b) (hab : b < a) (ha : a ≤ 1) (hδ : 0 < δ)
    (hδ2 : δ < 1 / 2) (c η : ℝ) (Q R kk TT : ℕ) (pY pN : ℝ)
    (eC : c = b + (a - b) / 4) (eη : η = (a - b) / 4)
    (eQ : Q = max 13 ⌈3 / (c ^ 2 - b ^ 2)⌉₊)
    (eR : R = ⌈4 * (Q : ℝ) / η⌉₊)
    (eK : kk = ⌈8 * (Q : ℝ) * (R : ℝ) * c / η * Real.log (8 * Real.exp 1 * (Q : ℝ) * c / η)⌉₊)
    (ePY : pY = a ^ kk) (ePN : pN = ((a + b) / 2) ^ kk)
    (eT : TT = ⌈min 2 (8 * pY) / (pY - pN) ^ 2 * Real.log (4 / δ)⌉₊) :
    ((kk * TT : ℕ) : ℝ) ≤
      Real.exp ((66 * (2 * 10 ^ 9) + 8) * ((a - b)⁻¹) ^ 5 *
        Real.log (Real.exp 1 / (a - b)) ^ 2) * Real.log (2 / δ) := by
  set Ck : ℝ := 2 * 10 ^ 9 with hCk
  have hCk0 : 0 < Ck := by norm_num [hCk]
  -- basic quantities
  have hΔ0 : 0 < a - b := by linarith
  have hΔ1 : a - b ≤ 1 := by linarith
  have ha0 : 0 < a := by linarith
  obtain ⟨u, hudef⟩ : ∃ u : ℝ, u = (a - b)⁻¹ := ⟨_, rfl⟩
  rw [← hudef]
  have hu0 : 0 < u := by rw [hudef]; positivity
  have hu1 : 1 ≤ u := by rw [hudef]; exact one_le_inv_iff₀.mpr ⟨hΔ0, hΔ1⟩
  have huΔ : u * (a - b) = 1 := by rw [hudef]; exact inv_mul_cancel₀ hΔ0.ne'
  obtain ⟨y, hydef⟩ : ∃ y : ℝ, y = Real.log (Real.exp 1 / (a - b)) := ⟨_, rfl⟩
  rw [← hydef]
  have hy : y = 1 + Real.log u := by
    rw [hydef, hudef, div_eq_mul_inv, Real.log_mul (Real.exp_pos 1).ne' (inv_ne_zero hΔ0.ne'),
      Real.log_exp]
  have hlogu0 : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hy1 : 1 ≤ y := by rw [hy]; linarith
  have hlogu_le : Real.log u ≤ y := by rw [hy]; linarith
  have hu_le : u ≤ Real.exp y := by
    calc u = Real.exp (Real.log u) := (Real.exp_log hu0).symm
      _ ≤ Real.exp y := Real.exp_le_exp.mpr hlogu_le
  have hu5 : 1 ≤ u ^ 5 := one_le_pow₀ hu1
  have hu5y : 1 ≤ u ^ 5 * y := one_le_mul_of_one_le_of_one_le hu5 hy1
  have hy2 : 1 ≤ y ^ 2 := one_le_pow₀ hy1
  have hu5y2 : 1 ≤ u ^ 5 * y ^ 2 := one_le_mul_of_one_le_of_one_le hu5 hy2
  have hyle : y ≤ u ^ 5 * y ^ 2 := by
    calc y = 1 * y := (one_mul y).symm
      _ ≤ (u ^ 5 * y) * y := mul_le_mul_of_nonneg_right hu5y (by linarith)
      _ = u ^ 5 * y ^ 2 := by ring
  -- c and q
  have hc0 : 0 < c := by rw [eC]; linarith
  have hc1 : c ≤ 1 := by rw [eC]; linarith
  have hcb : c ^ 2 - b ^ 2 = (a - b) / 4 * (c + b) := by rw [eC]; ring
  have hcb0 : 0 < c ^ 2 - b ^ 2 := by rw [hcb]; positivity
  have hcb16 : (a - b) ^ 2 / 16 ≤ c ^ 2 - b ^ 2 := by
    rw [hcb, eC]
    have : 0 ≤ (a - b) * b := mul_nonneg hΔ0.le hb
    nlinarith
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = 3 / (c ^ 2 - b ^ 2) := ⟨_, rfl⟩
  rw [← hxdef] at eQ
  have hx0 : 0 ≤ x := by rw [hxdef]; positivity
  have hq : (Q : ℝ) = max 13 (⌈x⌉₊ : ℝ) := by rw [eQ, Nat.cast_max]; norm_num
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = (Q : ℝ) := ⟨_, rfl⟩
  rw [← hqdef] at hq eR eK
  have hq13 : 13 ≤ q := by rw [hq]; exact le_max_left _ _
  have hq0 : 0 < q := by linarith
  have hqx : q ≤ 14 + x := by
    rw [hq]
    have := Nat.ceil_lt_add_one hx0
    exact max_le (by linarith) (by linarith)
  have hx48 : x ≤ 48 * u ^ 2 := by
    rw [hxdef]
    calc 3 / (c ^ 2 - b ^ 2) ≤ 3 / ((a - b) ^ 2 / 16) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hcb16
      _ = 48 * u ^ 2 := by rw [hudef, inv_pow]; field_simp; ring
  have hu2 : 1 ≤ u ^ 2 := one_le_pow₀ hu1
  have hq62 : q ≤ 62 * u ^ 2 := by linarith
  have hqc : q * c ≤ 26 * u := by
    have h1 : x * c ≤ 12 * u := by
      rw [hxdef, div_mul_eq_mul_div, div_le_iff₀ hcb0, hcb]
      have : 12 * u * ((a - b) / 4 * (c + b)) = 3 * (u * (a - b)) * (c + b) := by ring
      rw [this, huΔ]
      linarith
    calc q * c ≤ (14 + x) * c := mul_le_mul_of_nonneg_right hqx hc0.le
      _ = 14 * c + x * c := by ring
      _ ≤ 14 * u + 12 * u := by linarith
      _ = 26 * u := by ring
  -- R
  have h4q : 4 * q / η = 16 * q * u := by
    rw [eη, hudef]; field_simp; ring
  rw [h4q] at eR
  have hqu : 13 ≤ q * u := by nlinarith
  have hR17 : (R : ℝ) ≤ 17 * q * u := by
    rw [eR]
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 16 * q * u by positivity)
    linarith
  have hR1 : (1 : ℝ) ≤ R := by
    rw [eR]
    apply Nat.one_le_cast.mpr
    apply Nat.one_le_iff_ne_zero.mpr
    intro h
    rw [Nat.ceil_eq_zero] at h
    linarith
  -- K0 and L
  have hK0eq : 8 * q * (R : ℝ) * c / η = 32 * R * (q * c) * u := by
    rw [eη, hudef]; field_simp; ring
  have hK0 : 8 * q * (R : ℝ) * c / η ≤ 876928 * u ^ 5 := by
    rw [hK0eq]
    calc 32 * (R : ℝ) * (q * c) * u = R * (32 * (q * c) * u) := by ring
      _ ≤ (17 * q * u) * (32 * (q * c) * u) :=
          mul_le_mul_of_nonneg_right hR17 (by positivity)
      _ = (q * c) * (544 * q * u ^ 2) := by ring
      _ ≤ (26 * u) * (544 * q * u ^ 2) := mul_le_mul_of_nonneg_right hqc (by positivity)
      _ = q * (14144 * u ^ 3) := by ring
      _ ≤ (62 * u ^ 2) * (14144 * u ^ 3) := mul_le_mul_of_nonneg_right hq62 (by positivity)
      _ = 876928 * u ^ 5 := by ring
  have hK0pos : 0 < 8 * q * (R : ℝ) * c / η := by
    rw [hK0eq]
    have : (0 : ℝ) < R := by linarith
    positivity
  have hLeq : 8 * Real.exp 1 * q * c / η = 32 * Real.exp 1 * (q * c) * u := by
    rw [eη, hudef]; field_simp; ring
  have he2 : 2 < Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have hcu : 1 / 4 ≤ c * u := by
    rw [eC]
    have : (b + (a - b) / 4) * u = b * u + (u * (a - b)) / 4 := by ring
    rw [this, huΔ]
    have : 0 ≤ b * u := mul_nonneg hb hu0.le
    linarith
  have hL1 : 1 < 8 * Real.exp 1 * q * c / η := by
    rw [hLeq]
    have h1 : 32 * Real.exp 1 * (q * c) * u = (32 * Real.exp 1) * q * (c * u) := by ring
    rw [h1]
    have h2 : (32 * 2) * 13 * (1 / 4) ≤ (32 * Real.exp 1) * q * (c * u) := by
      apply mul_le_mul _ hcu (by norm_num) (by positivity)
      exact mul_le_mul (by linarith) hq13 (by norm_num) (by positivity)
    linarith
  have hLle : 8 * Real.exp 1 * q * c / η ≤ 2262 * u ^ 2 := by
    have he3 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    rw [hLeq]
    calc 32 * Real.exp 1 * (q * c) * u = (q * c) * (32 * Real.exp 1 * u) := by ring
      _ ≤ (26 * u) * (32 * Real.exp 1 * u) := mul_le_mul_of_nonneg_right hqc (by positivity)
      _ = Real.exp 1 * (832 * u ^ 2) := by ring
      _ ≤ 2.7182818286 * (832 * u ^ 2) := mul_le_mul_of_nonneg_right he3.le (by positivity)
      _ ≤ 2262 * u ^ 2 := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg u)
  have hlogL0 : 0 < Real.log (8 * Real.exp 1 * q * c / η) := Real.log_pos hL1
  have hlogL : Real.log (8 * Real.exp 1 * q * c / η) ≤ 2264 * y := by
    have h1 : Real.log (8 * Real.exp 1 * q * c / η) ≤ Real.log (2262 * (u * u)) := by
      rw [← sq]
      exact Real.log_le_log (lt_trans zero_lt_one hL1) hLle
    have h2 : Real.log (2262 * (u * u)) = Real.log 2262 + (Real.log u + Real.log u) := by
      have h2262 : (2262 : ℝ) ≠ 0 := by norm_num
      rw [Real.log_mul h2262 (mul_pos hu0 hu0).ne', Real.log_mul hu0.ne' hu0.ne']
    have h3 : Real.log 2262 ≤ 2262 := Real.log_le_self (by norm_num)
    linarith only [h1, h2, h3, hlogu_le, hy1]
  -- k
  have hkle : (kk : ℝ) ≤ Ck * u ^ 5 * y := by
    have hpos : 0 ≤ 8 * q * (R : ℝ) * c / η * Real.log (8 * Real.exp 1 * q * c / η) :=
      (mul_pos hK0pos hlogL0).le
    have h1 : (kk : ℝ) < 8 * q * (R : ℝ) * c / η * Real.log (8 * Real.exp 1 * q * c / η) + 1 := by
      rw [eK]; exact Nat.ceil_lt_add_one hpos
    have hu5' : 0 ≤ 876928 * u ^ 5 := mul_nonneg (by norm_num) (pow_nonneg hu0.le 5)
    have h2 : 8 * q * (R : ℝ) * c / η * Real.log (8 * Real.exp 1 * q * c / η) ≤
        876928 * u ^ 5 * (2264 * y) :=
      mul_le_mul hK0 hlogL hlogL0.le hu5'
    have h3 : 876928 * u ^ 5 * (2264 * y) + 1 ≤ Ck * u ^ 5 * y := by
      have e1 : 876928 * u ^ 5 * (2264 * y) = 1985364992 * (u ^ 5 * y) := by ring
      have e2 : Ck * u ^ 5 * y = 2000000000 * (u ^ 5 * y) := by rw [hCk]; ring
      rw [e1, e2]
      linarith only [hu5y]
    linarith only [h1, h2, h3]
  have hk1 : 1 ≤ kk := by
    rw [eK]
    apply Nat.one_le_iff_ne_zero.mpr
    intro h
    rw [Nat.ceil_eq_zero] at h
    have := mul_pos hK0pos hlogL0
    linarith
  -- the acceptance gap
  have hpY0 : 0 < pY := by rw [ePY]; positivity
  have hgap : (a - b) / 2 * pY ≤ pY - pN := by
    rw [ePY, ePN]
    have := pow_sub_pow_ge a ((a + b) / 2) (by linarith) (by linarith) ha kk hk1
    have h2 : a - (a + b) / 2 = (a - b) / 2 := by ring
    rw [h2] at this
    exact this
  have hgap0 : 0 < (a - b) / 2 * pY := by positivity
  have hpYk : pY⁻¹ ≤ u ^ kk := by
    rw [ePY, hudef, inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hΔ0.le (by linarith) kk)
  have hratio : min 2 (8 * pY) / (pY - pN) ^ 2 ≤ 32 * u ^ (kk + 2) := by
    have h1 : min 2 (8 * pY) / (pY - pN) ^ 2 ≤ 8 * pY / ((a - b) / 2 * pY) ^ 2 := by
      apply div_le_div₀ (by positivity) (min_le_right _ _) (by positivity)
      exact pow_le_pow_left₀ hgap0.le hgap 2
    have h2 : 8 * pY / ((a - b) / 2 * pY) ^ 2 = 32 * u ^ 2 * pY⁻¹ := by
      rw [hudef]; field_simp; ring
    rw [h2] at h1
    calc min 2 (8 * pY) / (pY - pN) ^ 2 ≤ 32 * u ^ 2 * pY⁻¹ := h1
      _ ≤ 32 * u ^ 2 * u ^ kk := mul_le_mul_of_nonneg_left hpYk (by positivity)
      _ = 32 * u ^ (kk + 2) := by ring
  -- logarithms of `δ`
  have hlog2 : 1 ≤ Real.log (2 / δ) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have : 4 < 2 / δ := by rw [lt_div_iff₀ hδ]; linarith
    have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    linarith only [this, he]
  have hlog4 : Real.log (4 / δ) ≤ 2 * Real.log (2 / δ) := by
    have h1 : Real.log (4 / δ) = Real.log 2 + Real.log (2 / δ) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
    have h2 : Real.log 2 ≤ Real.log (2 / δ) :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ]; linarith)
    linarith
  -- T
  have hukk : 1 ≤ u ^ (kk + 2) := one_le_pow₀ hu1
  have hTle : (TT : ℝ) ≤ 65 * u ^ (kk + 2) * Real.log (2 / δ) := by
    rw [eT]
    have hlog40 : 0 ≤ Real.log (4 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
    have hpos : 0 ≤ min 2 (8 * pY) / (pY - pN) ^ 2 * Real.log (4 / δ) := by
      apply mul_nonneg _ hlog40
      exact div_nonneg (le_min (by norm_num) (by positivity)) (sq_nonneg _)
    have h1 := Nat.ceil_lt_add_one hpos
    have h2 : min 2 (8 * pY) / (pY - pN) ^ 2 * Real.log (4 / δ) ≤
        32 * u ^ (kk + 2) * (2 * Real.log (2 / δ)) :=
      mul_le_mul hratio hlog4 hlog40 (by positivity)
    have h3 : 1 ≤ u ^ (kk + 2) * Real.log (2 / δ) := one_le_mul_of_one_le_of_one_le hukk hlog2
    linarith
  -- the exponential bound
  have hukexp : u ^ kk ≤ Real.exp (Ck * u ^ 5 * y ^ 2) := by
    have h1 : u ^ kk = Real.exp (kk * Real.log u) := by
      rw [Real.exp_nat_mul, Real.exp_log hu0]
    rw [h1, Real.exp_le_exp]
    calc (kk : ℝ) * Real.log u ≤ (Ck * u ^ 5 * y) * y :=
          mul_le_mul hkle hlogu_le hlogu0 (by positivity)
      _ = Ck * u ^ 5 * y ^ 2 := by ring
  have hpre : 65 * Ck * u ^ 7 * y ≤ Real.exp (65 * Ck + 8 * y) := by
    have h1 : 65 * Ck ≤ Real.exp (65 * Ck) := by linarith [Real.add_one_le_exp (65 * Ck)]
    have h2 : u ^ 7 ≤ Real.exp (7 * y) := by
      calc u ^ 7 ≤ Real.exp y ^ 7 := pow_le_pow_left₀ hu0.le hu_le 7
        _ = Real.exp (7 * y) := by rw [← Real.exp_nat_mul]; norm_num
    have h3 : y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
    calc 65 * Ck * u ^ 7 * y ≤ Real.exp (65 * Ck) * Real.exp (7 * y) * Real.exp y := by
          apply mul_le_mul _ h3 (by linarith) (by positivity)
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = Real.exp (65 * Ck + 8 * y) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have hexpo : 65 * Ck + 8 * y + Ck * u ^ 5 * y ^ 2 ≤ (66 * Ck + 8) * u ^ 5 * y ^ 2 := by
    have h1 : 65 * Ck ≤ 65 * Ck * (u ^ 5 * y ^ 2) := le_mul_of_one_le_right (by positivity) hu5y2
    have h2 : 8 * y ≤ 8 * (u ^ 5 * y ^ 2) := by linarith
    nlinarith
  -- assemble
  have hmain : ((kk * TT : ℕ) : ℝ) ≤ 65 * Ck * u ^ 7 * y * u ^ kk * Real.log (2 / δ) := by
    push_cast
    calc (kk : ℝ) * TT ≤ (Ck * u ^ 5 * y) * (65 * u ^ (kk + 2) * Real.log (2 / δ)) :=
          mul_le_mul hkle hTle (Nat.cast_nonneg _) (by positivity)
      _ = 65 * Ck * u ^ 7 * y * u ^ kk * Real.log (2 / δ) := by ring
  calc ((kk * TT : ℕ) : ℝ) ≤ 65 * Ck * u ^ 7 * y * u ^ kk * Real.log (2 / δ) := hmain
    _ ≤ Real.exp (65 * Ck + 8 * y) * Real.exp (Ck * u ^ 5 * y ^ 2) * Real.log (2 / δ) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        exact mul_le_mul hpre hukexp (by positivity) (by positivity)
    _ = Real.exp (65 * Ck + 8 * y + Ck * u ^ 5 * y ^ 2) * Real.log (2 / δ) := by
        rw [← Real.exp_add]
    _ ≤ Real.exp ((66 * Ck + 8) * u ^ 5 * y ^ 2) * Real.log (2 / δ) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        rw [Real.exp_le_exp]
        exact hexpo

/-- **Proof of Theorem 3.8, copy count**, Bao, Helsen, Nguyen, *Fully tolerant product state testing and closest product state learning*, arXiv:2610.01979 (version of October 1st 2026, sha256 9e43ab25…), eqs. (75)–(78), p.18: "The exact copy count of this construction is
kT = k⌈min{2, 8a^k} log(4/δ)/[a^k − ((a + b)/2)^k]²⌉. (75) … kT ≤ exp(O(∆^{−5} log²(e/∆))) log(2/δ) =
2^{Õ(∆^{−5})} log(2/δ). (78)"

There is an absolute constant `C₁ > 0` such that for all `1 ≥ a > b ≥ 0` and `δ ∈ (0, 1/2)`, with `Δ = a − b` and
`k, T` from (68), (70), `kT ≤ exp(C₁ Δ^{−5} log²(e/Δ)) log(2/δ)`.

**Formalization Note** The `O(·)` in (78) is the absolute constant `C₁`, quantified before `a, b, δ`. -/
theorem solution :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ a b δ : ℝ, 0 ≤ b → b < a → a ≤ 1 → 0 < δ → δ < 1 / 2 →
      ((protoK a b * protoT a b δ : ℕ) : ℝ) ≤
        Real.exp (C₁ * (a - b) ^ (-5 : ℝ) * Real.log (Real.exp 1 / (a - b)) ^ 2) * Real.log (2 / δ) := by
  refine ⟨66 * (2 * 10 ^ 9) + 8, by norm_num, ?_⟩
  intro a b δ hb hab ha hδ hδ2
  have hΔ0 : 0 < a - b := by linarith
  have hrpow : (a - b) ^ (-5 : ℝ) = ((a - b)⁻¹) ^ 5 := by
    rw [Real.rpow_neg hΔ0.le, inv_pow]
    congr 1
    exact_mod_cast Real.rpow_natCast (a - b) 5
  rw [hrpow]
  exact core a b δ hb hab ha hδ hδ2 (protoC a b) (protoEta a b) (protoQ a b) (protoR a b)
    (protoK a b) (protoT a b δ) (protoPY a b) (protoPN a b) rfl rfl rfl rfl rfl rfl rfl rfl
