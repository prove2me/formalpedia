-- Prove2me | solution 1 for OptLindbladSim.lemma_7_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:36:20.738882+00:00
-- url     : https://prove2.me/submissions/a6bfb520-ae81-40ac-92cb-8621448a27e6

import Definitions.hex_16.hex_a4.Def_OptLindbladSim_Polynomials

set_option autoImplicit false
set_option synthInstance.maxSize 4096
open scoped Matrix ComplexConjugate ComplexOrder

open OptLindbladSim

private lemma C0_pos : 0 < C0 := by unfold C0; positivity

private lemma log_le_two_sqrt (w : ℝ) (hw : 0 < w) : Real.log w ≤ 2 * Real.sqrt w := by
  have hs : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw
  have h1 : Real.log (Real.sqrt w) ≤ Real.sqrt w - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log w = 2 * Real.log (Real.sqrt w) := by
    rw [← Real.log_rpow hs, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      Real.sq_sqrt hw.le]
  linarith

/-- The main estimate `q log(q/(C₀τ)) ≥ L + ½ log τ`. -/
private lemma key_bound (c τ L q : ℝ) (hc : c = Real.exp 2 * C0) (hτ : 0 < τ) (hL : 0 < L)
    (hq1 : c * τ ≤ q)
    (hq2 : c * (L / Real.log (Real.exp 1 + L / τ)) ≤ q) :
    L + Real.log τ / 2 ≤ q * Real.log (q / (C0 * τ)) := by
  have hC0 := C0_pos
  have he2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hc_big : 8 ≤ c := by
    rw [hc]
    have : (8 : ℝ) ≤ C0 := by
      unfold C0
      have := Real.add_one_le_exp (1 : ℝ)
      nlinarith
    nlinarith
  have hcpos : 0 < c := by linarith
  have hqpos : 0 < q := lt_of_lt_of_le (mul_pos hcpos hτ) hq1
  have hlogτ : Real.log τ ≤ τ - 1 := Real.log_le_sub_one_of_pos hτ
  set u := L / τ with hu
  have hupos : 0 < u := div_pos hL hτ
  have hLu : L = u * τ := by rw [hu]; field_simp
  by_cases hcase : u ≤ Real.exp 1
  · -- `q ≥ cτ` gives `q/(C₀τ) ≥ e²`
    have hy : Real.exp 2 ≤ q / (C0 * τ) := by
      rw [le_div_iff₀ (mul_pos hC0 hτ)]
      calc Real.exp 2 * (C0 * τ) = c * τ := by rw [hc]; ring
        _ ≤ q := hq1
    have hlogy : 2 ≤ Real.log (q / (C0 * τ)) := by
      rw [← Real.log_exp 2]
      exact Real.log_le_log (Real.exp_pos 2) hy
    have he1 : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9; norm_num at this; linarith
    calc L + Real.log τ / 2 ≤ 3 * τ + τ / 2 := by
          rw [hLu]
          have : u * τ ≤ 3 * τ := by nlinarith
          linarith
      _ ≤ 2 * (c * τ) := by nlinarith
      _ ≤ 2 * q := by linarith
      _ ≤ q * Real.log (q / (C0 * τ)) := by nlinarith
  · push_neg at hcase
    set w := Real.exp 1 + u with hw
    have hwpos : 0 < w := by positivity
    have hlogw1 : 1 ≤ Real.log w := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by rw [hw]; linarith)
    have hlogwpos : 0 < Real.log w := by linarith
    have hu_half : w / 2 ≤ u := by rw [hw]; linarith
    have hsqrt : 0 < Real.sqrt w := Real.sqrt_pos.mpr hwpos
    have hlogw_le : Real.log w ≤ 2 * Real.sqrt w := log_le_two_sqrt w hwpos
    -- `q/(C₀τ) ≥ √w`
    have hy : Real.sqrt w ≤ q / (C0 * τ) := by
      rw [le_div_iff₀ (mul_pos hC0 hτ)]
      have h1 : c * (L / Real.log w) = Real.exp 2 * C0 * τ * (u / Real.log w) := by
        rw [hc, hLu]; field_simp
      have h2 : Real.sqrt w ≤ u / Real.log w * 4 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlogwpos]
        have hsq : Real.sqrt w * Real.sqrt w = w := Real.mul_self_sqrt hwpos.le
        nlinarith
      have h3 : (4 : ℝ) ≤ Real.exp 2 := by
        have := Real.add_one_le_exp (2 : ℝ)
        have h4 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have h5 := Real.add_one_le_exp (1 : ℝ)
        nlinarith
      have h6 : 0 ≤ u / Real.log w := div_nonneg hupos.le hlogwpos.le
      calc Real.sqrt w * (C0 * τ) ≤ (u / Real.log w * 4) * (C0 * τ) := by
            apply mul_le_mul_of_nonneg_right h2 (by positivity)
        _ ≤ Real.exp 2 * C0 * τ * (u / Real.log w) := by
            nlinarith [mul_nonneg (sub_nonneg.mpr h3) (mul_nonneg (mul_pos hC0 hτ).le h6)]
        _ = c * (L / Real.log w) := h1.symm
        _ ≤ q := hq2
    have hlogy : Real.log w / 2 ≤ Real.log (q / (C0 * τ)) := by
      have : Real.log (Real.sqrt w) = Real.log w / 2 := by
        rw [Real.log_sqrt hwpos.le]
      rw [← this]
      exact Real.log_le_log hsqrt hy
    have hlogy0 : 0 ≤ Real.log (q / (C0 * τ)) := le_trans (by positivity) hlogy
    have hτL : τ ≤ L := by
      rw [hLu]
      have he1 : (1 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
      have : (1 : ℝ) ≤ u := le_trans he1 hcase.le
      nlinarith
    calc L + Real.log τ / 2 ≤ 2 * L := by linarith
      _ ≤ c * L / 2 := by nlinarith
      _ = c * (L / Real.log w) * (Real.log w / 2) := by field_simp
      _ ≤ q * Real.log (q / (C0 * τ)) := by
          apply mul_le_mul hq2 hlogy (by positivity) hqpos.le

theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∃ C' : ℝ, ∀ ε τ : ℝ, 0 < ε → ε ≤ 1 / 2 → 0 < τ →
      C0 * τ ≤ (⌈c * (τ + Real.log (20 / ε) /
          Real.log (Real.exp 1 + Real.log (20 / ε) / τ))⌉₊ : ℝ) ∧
      etaQ τ ⌈c * (τ + Real.log (20 / ε) /
          Real.log (Real.exp 1 + Real.log (20 / ε) / τ))⌉₊ ≤ ε / 20 ∧
      (ε < 2 * τ →
        (⌈c * (τ + Real.log (20 / ε) / Real.log (Real.exp 1 + Real.log (20 / ε) / τ))⌉₊ : ℝ) ≤
          C' * (τ + Real.log (1 / ε) / Real.log (Real.exp 1 + Real.log (1 / ε) / τ))) := by
  have hC0 := C0_pos
  set c : ℝ := Real.exp 2 * C0 with hc
  have hcpos : 0 < c := by positivity
  have he2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  refine ⟨c, hcpos, 6 * c + 4, ?_⟩
  intro ε τ hε hε2 hτ
  set L := Real.log (20 / ε) with hLdef
  have h20 : (1 : ℝ) < 20 / ε := by rw [lt_div_iff₀ hε]; linarith
  have hL : 0 < L := Real.log_pos h20
  set lw := Real.log (Real.exp 1 + L / τ) with hlw
  have hlw1 : 1 ≤ lw := by
    rw [hlw]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos 1) (by have := div_pos hL hτ; linarith)
  have hlwpos : 0 < lw := by linarith
  set Q := c * (τ + L / lw) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set q := ⌈Q⌉₊ with hq
  have hQq : Q ≤ (q : ℝ) := Nat.le_ceil Q
  have hq1 : c * τ ≤ (q : ℝ) := by
    have : c * τ ≤ Q := by
      rw [hQ]; have := div_pos hL hlwpos; nlinarith
    linarith
  have hq2 : c * (L / lw) ≤ (q : ℝ) := by
    have : c * (L / lw) ≤ Q := by rw [hQ, mul_add]; linarith [mul_pos hcpos hτ]
    linarith
  have hqpos : (0 : ℝ) < q := lt_of_lt_of_le (mul_pos hcpos hτ) hq1
  refine ⟨?_, ?_, ?_⟩
  · -- `q ≥ C₀ τ`
    calc C0 * τ ≤ c * τ := by
          rw [hc]; nlinarith [mul_nonneg (sub_nonneg.mpr he2) (mul_pos hC0 hτ).le]
      _ ≤ q := hq1
  · -- `η_q ≤ ε/20`
    have hkey := key_bound c τ L q hc hτ hL hq1 hq2
    set y := (q : ℝ) / (C0 * τ) with hy
    have hypos : 0 < y := div_pos hqpos (mul_pos hC0 hτ)
    -- `y^q ≥ (20/ε) √τ`
    have hyq : (20 / ε) * Real.sqrt τ ≤ y ^ q := by
      have h1 : y ^ q = Real.exp (q * Real.log y) := by
        rw [Real.exp_nat_mul, Real.exp_log hypos]
      have h2 : (20 / ε) * Real.sqrt τ = Real.exp (L + Real.log τ / 2) := by
        rw [Real.exp_add, hLdef, Real.exp_log (by positivity)]
        congr 1
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hτ]
        ring_nf
      rw [h1, h2]
      exact Real.exp_le_exp.mpr hkey
    unfold etaQ
    have hx : C0 * τ / (q : ℝ) = y⁻¹ := by rw [hy, inv_div]
    rw [hx, inv_pow]
    have hyqpos : 0 < y ^ q := pow_pos hypos q
    rw [← div_eq_mul_inv, div_le_iff₀ hyqpos]
    have hsq : 0 ≤ Real.sqrt τ := Real.sqrt_nonneg τ
    calc Real.sqrt τ = ε / 20 * ((20 / ε) * Real.sqrt τ) := by field_simp
      _ ≤ ε / 20 * y ^ q := by apply mul_le_mul_of_nonneg_left hyq (by positivity)
  · -- the upper bound (92)
    intro hε2τ
    set L' := Real.log (1 / ε) with hL'def
    have h2e : (2 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
    have hL'2 : Real.log 2 ≤ L' := Real.log_le_log (by norm_num) h2e
    have hlog2 : (0.69 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have hL'pos : 0 < L' := by linarith
    have hLsplit : L = Real.log 20 + L' := by
      rw [hLdef, hL'def, ← Real.log_mul (by norm_num) (by positivity)]
      congr 1; field_simp
    have hlog20 : Real.log 20 < 3 := by
      have h := Real.exp_one_gt_d9
      have : (20 : ℝ) < Real.exp 3 := by
        have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [h3]
        have h4 : (2.7182818283 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
          pow_lt_pow_left₀ h (by norm_num) (by norm_num)
        norm_num at h4 ⊢
        linarith
      rw [Real.log_lt_iff_lt_exp (by norm_num)]; exact this
    have hLL' : L ≤ 6 * L' := by rw [hLsplit]; nlinarith
    have hL'L : L' ≤ L := by rw [hLsplit]; have := Real.log_pos (show (1:ℝ) < 20 by norm_num); linarith
    set lw' := Real.log (Real.exp 1 + L' / τ) with hlw'
    have hlw'1 : 1 ≤ lw' := by
      rw [hlw']
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ _ := Real.log_le_log (Real.exp_pos 1) (by have := div_pos hL'pos hτ; linarith)
    have hlw'pos : 0 < lw' := by linarith
    have hlw'lw : lw' ≤ lw := by
      rw [hlw', hlw]
      apply Real.log_le_log (by positivity)
      have : L' / τ ≤ L / τ := div_le_div_of_nonneg_right hL'L hτ.le
      linarith
    -- `L/lw ≤ 6 L'/lw'`
    have hratio : L / lw ≤ 6 * (L' / lw') := by
      calc L / lw ≤ 6 * L' / lw := div_le_div_of_nonneg_right hLL' hlwpos.le
        _ ≤ 6 * L' / lw' := div_le_div_of_nonneg_left (by positivity) hlw'pos hlw'lw
        _ = 6 * (L' / lw') := by ring
    -- `1 ≤ 4 L'/lw'`
    have hone : 1 ≤ 4 * (L' / lw') := by
      set t := 1 / ε with ht
      have htpos : 0 < t := by positivity
      have hLt : L' ≤ t := by
        have := Real.log_le_sub_one_of_pos htpos; rw [hL'def]; linarith
      have hτt : L' / τ ≤ 2 * L' * t := by
        rw [div_le_iff₀ hτ]
        have : 1 ≤ 2 * τ * t := by
          rw [ht]; rw [mul_one_div, le_div_iff₀ hε]; linarith
        nlinarith
      have he3 : Real.exp 1 ≤ 3 := by
        have := Real.exp_one_lt_d9; norm_num at this; linarith
      have hbound : Real.exp 1 + L' / τ ≤ 3 * t ^ 2 := by nlinarith
      have hlw'4 : lw' ≤ 4 * L' := by
        calc lw' ≤ Real.log (3 * t ^ 2) := Real.log_le_log (by positivity) hbound
          _ = Real.log 3 + 2 * Real.log t := by
              rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
          _ ≤ 4 * L' := by
              have h3 : Real.log 3 ≤ 2 * Real.log t := by
                rw [← Real.log_rpow htpos]
                apply Real.log_le_log (by norm_num)
                rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
                nlinarith
              have hlt : Real.log t = L' := by rw [ht, hL'def]
              linarith
      rw [mul_div_assoc', le_div_iff₀ hlw'pos]
      linarith
    have hceil : (q : ℝ) < Q + 1 := Nat.ceil_lt_add_one hQ0
    have hpos' : 0 ≤ L' / lw' := div_nonneg hL'pos.le hlw'pos.le
    calc (q : ℝ) ≤ Q + 1 := hceil.le
      _ = c * τ + c * (L / lw) + 1 := by rw [hQ]; ring
      _ ≤ c * τ + c * (6 * (L' / lw')) + 4 * (L' / lw') := by
          linarith [mul_le_mul_of_nonneg_left hratio hcpos.le, hone]
      _ ≤ (6 * c + 4) * (τ + L' / lw') := by
          have e : (6 * c + 4) * (τ + L' / lw') =
              6 * (c * τ) + 4 * τ + c * (6 * (L' / lw')) + 4 * (L' / lw') := by ring
          rw [e]
          linarith [mul_pos hcpos hτ]
