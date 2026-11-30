-- Prove2me | solution 1 for OnlineRealSampling.Exact.theorem_5_9
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:39:05.530826+00:00
-- url     : https://prove2.me/submissions/5995533d-15b0-4951-a982-326359abb95a

import Mathlib
import Definitions.hex_d5.hex_23.Def_OnlineRealSampling_Exact_Algorithms
import Theorems.hex_6a.hex_41.Thm_OnlineRealSampling_Exact_theorem_5_8
import Theorems.hex_05.hex_b4.Thm_OnlineRealSampling_Exact_lemma_C_1
import Theorems.hex_89.hex_e5.Thm_OnlineRealSampling_Exact_Aux_sample_law

open MeasureTheory
open scoped ENNReal
open OnlineRealSampling.Exact
namespace F18

lemma e_ge_two : (2:ℝ) ≤ Real.exp 1 := by
  have := Real.add_one_le_exp (1:ℝ); linarith

lemma slog_ge_one (x : ℝ) : 1 ≤ slog x := by
  unfold slog
  calc (1:ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ _ := Real.log_le_log (Real.exp_pos 1) (le_max_right _ _)

lemma slog_pos (x : ℝ) : 0 < slog x := lt_of_lt_of_le one_pos (slog_ge_one x)

lemma slog_mono {x y : ℝ} (h : x ≤ y) : slog x ≤ slog y := by
  unfold slog
  exact Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 1) (le_max_right _ _))
    (max_le_max h le_rfl)

lemma slog_max_one (y : ℝ) : slog (max y 1) = slog y := by
  unfold slog
  have : (1:ℝ) ≤ Real.exp 1 := by have := e_ge_two; linarith
  rw [max_assoc, max_eq_right this]

/-- If `z ≤ max(y,e)^n` with `n ≥ 1` then `slog z ≤ n slog y`. -/
lemma slog_le_of (z y : ℝ) (n : ℕ) (hn : 1 ≤ n) (h : z ≤ (max y (Real.exp 1)) ^ n) :
    slog z ≤ n * slog y := by
  unfold slog
  set a := max y (Real.exp 1) with ha
  have hae : Real.exp 1 ≤ a := le_max_right _ _
  have ha1 : 1 ≤ a := le_trans (by have := e_ge_two; linarith) hae
  have han : a ≤ a ^ n := by
    calc a = a ^ 1 := (pow_one a).symm
      _ ≤ a ^ n := pow_le_pow_right₀ ha1 hn
  have hm : max z (Real.exp 1) ≤ a ^ n := max_le h (le_trans hae han)
  calc Real.log (max z (Real.exp 1)) ≤ Real.log (a ^ n) :=
        Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 1) (le_max_right _ _)) hm
    _ = n * Real.log a := Real.log_pow a n

lemma max_e_ge_two (y : ℝ) : 2 ≤ max y (Real.exp 1) := le_trans e_ge_two (le_max_right _ _)

lemma slog_two_mul {x : ℝ} (hx : 0 ≤ x) : slog (2 * x) ≤ 2 * slog x := by
  have := slog_le_of (2 * x) x 2 (by norm_num) (by
    have h2 := max_e_ge_two x
    have h3 : x ≤ max x (Real.exp 1) := le_max_left _ _
    nlinarith)
  simpa using this

lemma slog_sq {x : ℝ} (hx : 0 ≤ x) : slog (x ^ 2) ≤ 2 * slog x := by
  have := slog_le_of (x ^ 2) x 2 (by norm_num) (by
    have h3 : x ≤ max x (Real.exp 1) := le_max_left _ _
    exact pow_le_pow_left₀ hx h3 2)
  simpa using this

lemma slog_four_sq {q : ℝ} (hq : 0 ≤ q) : slog (4 * q ^ 2) ≤ 4 * slog q := by
  have := slog_le_of (4 * q ^ 2) q 4 (by norm_num) (by
    have h2 := max_e_ge_two q
    have h3 : q ≤ max q (Real.exp 1) := le_max_left _ _
    set a := max q (Real.exp 1)
    have : q ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hq h3 2
    have : 4 ≤ a ^ 2 := by nlinarith
    nlinarith)
  simpa using this

lemma slog_two_pow_mul {q : ℝ} (hq : 0 ≤ q) (j : ℕ) : slog (2 ^ j * q) ≤ (j + 1) * slog q := by
  have := slog_le_of (2 ^ j * q) q (j + 1) (by omega) (by
    have h2 := max_e_ge_two q
    have h3 : q ≤ max q (Real.exp 1) := le_max_left _ _
    set a := max q (Real.exp 1)
    have h4 : (2:ℝ) ^ j ≤ a ^ j := pow_le_pow_left₀ (by norm_num) h2 j
    rw [pow_succ]
    exact mul_le_mul h4 h3 hq (pow_nonneg (by linarith) j))
  simpa using this

lemma slog_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : slog (x + y) ≤ slog x + slog y := by
  unfold slog
  set a := max x (Real.exp 1)
  set b := max y (Real.exp 1)
  have ha : 2 ≤ a := max_e_ge_two x
  have hb : 2 ≤ b := max_e_ge_two y
  have hxa : x ≤ a := le_max_left _ _
  have hyb : y ≤ b := le_max_left _ _
  have hea : Real.exp 1 ≤ a := le_max_right _ _
  have hm : max (x + y) (Real.exp 1) ≤ a * b := by
    apply max_le
    · nlinarith
    · nlinarith
  calc Real.log (max (x + y) (Real.exp 1)) ≤ Real.log (a * b) :=
        Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 1) (le_max_right _ _)) hm
    _ = Real.log a + Real.log b := Real.log_mul (by positivity) (by positivity)

/-- Polynomial bound on `[1,∞)`. -/
lemma poly_bound (g : Polynomial ℝ) (z : ℝ) (hz : 1 ≤ z) :
    g.eval z ≤ (∑ i ∈ Finset.range (g.natDegree + 1), |g.coeff i|) * z ^ g.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i ≤ g.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hz0 : 0 ≤ z := by linarith
  calc g.coeff i * z ^ i ≤ |g.coeff i| * z ^ i :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hz0 i)
    _ ≤ |g.coeff i| * z ^ g.natDegree :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz hi') (abs_nonneg _)

noncomputable def G1 (g : Polynomial ℝ) : ℝ :=
  max 1 (∑ i ∈ Finset.range (g.natDegree + 1), |g.coeff i|)

lemma G1_ge_one (g : Polynomial ℝ) : 1 ≤ G1 g := le_max_left _ _

lemma eval_le_G1 (g : Polynomial ℝ) (z : ℝ) (hz : 1 ≤ z) :
    g.eval z ≤ G1 g * z ^ g.natDegree :=
  (poly_bound g z hz).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (pow_nonneg (by linarith) _))

section CB
variable {w : ℕ} {O : OracleAccess} {C : ℝ → ℝ → ℝ}

lemma C_max (hC : CostBound w O C) (x ν : ℝ) : C x ν = C x (max ν 1) := by
  rcases lt_or_ge ν 1 with h | h
  · rw [hC.below_one x ν h, max_eq_right h.le]
  · rw [max_eq_left h]

lemma C_nonneg1 (hC : CostBound w O C) {x ν : ℝ} (hx : 0 ≤ x) (hν : 1 ≤ ν) : 0 ≤ C x ν :=
  le_trans (Nat.cast_nonneg _) (hC.arith_le x ν hx hν)

lemma C_nonneg (hC : CostBound w O C) {x : ℝ} (ν : ℝ) (hx : 0 ≤ x) : 0 ≤ C x ν := by
  rw [C_max hC]; exact C_nonneg1 hC hx (le_max_right _ _)

lemma ratio_ge_one {a b : ℝ} (h : b ≤ a) (hb : 0 < b) : 1 ≤ a / b := by
  rw [le_div_iff₀ hb]; linarith

lemma acc_bound (hC : CostBound w O C) {g : Polynomial ℝ} (hA : AccuracyEfficient g C)
    {x ν ν' : ℝ} (hx : 0 ≤ x) (hν : 1 ≤ ν) (hνν' : ν ≤ ν') :
    C x ν' ≤ G1 g * (slog ν' / slog ν) ^ g.natDegree * C x ν := by
  have hc := C_nonneg1 hC hx hν
  have hr : 1 ≤ slog ν' / slog ν := ratio_ge_one (slog_mono hνν') (slog_pos ν)
  rcases eq_or_lt_of_le hνν' with h | h
  · subst h
    have : 1 ≤ G1 g * (slog ν / slog ν) ^ g.natDegree :=
      one_le_mul_of_one_le_of_one_le (G1_ge_one g) (one_le_pow₀ hr)
    nlinarith
  · exact (hA x ν ν' hx hν h).trans (mul_le_mul_of_nonneg_right (eval_le_G1 g _ hr) hc)

lemma idx_bound (hC : CostBound w O C) {g : Polynomial ℝ} (hI : IndexEfficient g C)
    {x x' ν : ℝ} (hx : 0 ≤ x) (hxx' : x ≤ x') (hν : 1 ≤ ν) :
    C x' ν ≤ G1 g * (slog x' / slog x) ^ g.natDegree * C x ν := by
  have hc := C_nonneg1 hC hx hν
  have hr : 1 ≤ slog x' / slog x := ratio_ge_one (slog_mono hxx') (slog_pos x)
  rcases eq_or_lt_of_le hxx' with h | h
  · subst h
    have : 1 ≤ G1 g * (slog x / slog x) ^ g.natDegree :=
      one_le_mul_of_one_le_of_one_le (G1_ge_one g) (one_le_pow₀ hr)
    nlinarith
  · exact (hI x x' ν hν hx h).trans (mul_le_mul_of_nonneg_right (eval_le_G1 g _ hr) hc)

end CB

lemma pmf_nonneg {F : ℕ → ℝ} (hF : IsCDF F) (x : ℕ) : 0 ≤ pmf F x := by
  unfold pmf cdfPrev
  split_ifs with h
  · subst h; simpa using hF.nonneg_zero
  · have := hF.mono (Nat.sub_le x 1); linarith

lemma cdf_le_one {F : ℕ → ℝ} (hF : IsCDF F) (x : ℕ) : F x ≤ 1 :=
  hF.mono.ge_of_tendsto hF.tendsto_one x

lemma pmf_le_one {F : ℕ → ℝ} (hF : IsCDF F) (x : ℕ) : pmf F x ≤ 1 := by
  have h1 := cdf_le_one hF x
  unfold pmf cdfPrev
  split_ifs with h
  · linarith
  · have := hF.mono (Nat.zero_le (x - 1)); have := hF.nonneg_zero; linarith

lemma pmf_partial {F : ℕ → ℝ} (n : ℕ) : ∑ i ∈ Finset.range (n + 1), pmf F i = F n := by
  induction n with
  | zero => simp [pmf, cdfPrev]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp [pmf, cdfPrev]

lemma pmf_hasSum {F : ℕ → ℝ} (hF : IsCDF F) : HasSum (pmf F) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (pmf_nonneg hF)]
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  simpa [pmf_partial] using hF.tendsto_one

end F18

namespace F18

noncomputable def hfun (C : ℝ → ℝ → ℝ) (Δ : ℝ) (x y : ℝ) : ℝ := C x Δ + slog (x + y) * C (2 * x) y

section H
variable {w : ℕ} {O : OracleAccess} {C : ℝ → ℝ → ℝ} {g : Polynomial ℝ}

lemma hfun_nonneg (hC : CostBound w O C) {Δ : ℝ} (hΔ : 1 ≤ Δ) {x y : ℝ} (hx : 0 ≤ x) :
    0 ≤ hfun C Δ x y := by
  unfold hfun
  have := C_nonneg1 hC hx hΔ
  have := C_nonneg hC y (show 0 ≤ 2 * x by linarith)
  have := slog_ge_one (x + y)
  positivity

lemma hfun_monox (hC : CostBound w O C) {Δ : ℝ} (hΔ : 1 ≤ Δ) {x x' y : ℝ} (hx : 0 ≤ x)
    (hxx : x ≤ x') (hy : 0 ≤ y) : hfun C Δ x y ≤ hfun C Δ x' y := by
  unfold hfun
  have h1 := hC.mono_x x x' Δ hx hxx hΔ
  have h2 : C (2 * x) y ≤ C (2 * x') y := by
    rw [C_max hC (2 * x), C_max hC (2 * x')]
    exact hC.mono_x _ _ _ (by linarith) (by linarith) (le_max_right _ _)
  have h3 : slog (x + y) ≤ slog (x' + y) := slog_mono (by linarith)
  have := C_nonneg hC y (show 0 ≤ 2 * x by linarith)
  have := slog_ge_one (x + y)
  have := mul_le_mul h3 h2 (by linarith) (by linarith [slog_ge_one (x' + y)])
  linarith

lemma hfun_monoy (hC : CostBound w O C) {Δ : ℝ} {x y y' : ℝ} (hx : 0 ≤ x)
    (hyy : y ≤ y') : hfun C Δ x y ≤ hfun C Δ x y' := by
  unfold hfun
  have h2 : C (2 * x) y ≤ C (2 * x) y' := by
    rw [C_max hC (2 * x) y, C_max hC (2 * x) y']
    exact hC.mono_ν _ _ _ (by linarith) (le_max_right _ _) (max_le_max hyy le_rfl)
  have h3 : slog (x + y) ≤ slog (x + y') := slog_mono (by linarith)
  have := C_nonneg hC y (show 0 ≤ 2 * x by linarith)
  have := mul_le_mul h3 h2 (by linarith) (by linarith [slog_ge_one (x + y')])
  linarith

lemma hfun_ratio (hC : CostBound w O C) (hE : Efficient g C) {Δ : ℝ} (hΔ : 1 ≤ Δ)
    {x y x' y' : ℝ} (hx' : 0 ≤ x') (hxx : x' ≤ x) (hy' : 0 ≤ y') (hyy : y' ≤ y) :
    hfun C Δ x y ≤ (2 ^ (g.natDegree + 1) * G1 g ^ 2) *
      ((slog x * slog y) / (slog x' * slog y')) ^ (g.natDegree + 1) * hfun C Δ x' y' := by
  set d := g.natDegree
  set G := G1 g
  have hG : 1 ≤ G := G1_ge_one g
  have hx0 : 0 ≤ x := le_trans hx' hxx
  have hy0 : 0 ≤ y := le_trans hy' hyy
  set A := slog x / slog x' with hA
  set B := slog y / slog y' with hB
  have hA1 : 1 ≤ A := ratio_ge_one (slog_mono hxx) (slog_pos _)
  have hB1 : 1 ≤ B := ratio_ge_one (slog_mono hyy) (slog_pos _)
  have hR : (slog x * slog y) / (slog x' * slog y') = A * B := by
    rw [hA, hB]; field_simp
  rw [hR]
  set R := A * B with hRdef
  have hR1 : 1 ≤ R := one_le_mul_of_one_le_of_one_le hA1 hB1
  have hAR : A ≤ R := le_mul_of_one_le_right (by linarith) hB1
  have hBR : B ≤ R := le_mul_of_one_le_left (by linarith) hA1
  have h1 : C x Δ ≤ G * A ^ d * C x' Δ := idx_bound hC hE.2 hx' hxx hΔ
  have h2 : C (2 * x) y ≤ G * B ^ d * C (2 * x) (max y' 1) := by
    rw [C_max hC (2 * x) y]
    have := acc_bound hC hE.1 (x := 2 * x) (ν := max y' 1) (ν' := max y 1) (by linarith)
      (le_max_right _ _) (max_le_max hyy le_rfl)
    rwa [slog_max_one, slog_max_one] at this
  have h3 : C (2 * x) (max y' 1) ≤ G * (2 * A) ^ d * C (2 * x') y' := by
    have := idx_bound hC hE.2 (x := 2 * x') (x' := 2 * x) (ν := max y' 1) (by linarith)
      (by linarith) (le_max_right _ _)
    rw [← C_max hC (2 * x') y'] at this
    refine this.trans ?_
    have hr : slog (2 * x) / slog (2 * x') ≤ 2 * A := by
      rw [hA, ← mul_div_assoc]
      exact div_le_div₀ (by linarith [slog_ge_one x]) (slog_two_mul hx0) (slog_pos _)
        (slog_mono (by linarith))
    have hr0 : 0 ≤ slog (2 * x) / slog (2 * x') :=
      div_nonneg (le_trans zero_le_one (slog_ge_one _)) (slog_pos _).le
    have := C_nonneg hC y' (show 0 ≤ 2 * x' by linarith)
    gcongr
  have h4 : slog (x + y) ≤ 2 * R * slog (x' + y') := by
    have e1 := slog_add_le hx0 hy0
    have ex : slog x = A * slog x' := by rw [hA, div_mul_cancel₀ _ (slog_pos x').ne']
    have ey : slog y = B * slog y' := by rw [hB, div_mul_cancel₀ _ (slog_pos y').ne']
    have s1 : slog x' ≤ slog (x' + y') := slog_mono (by linarith)
    have s2 : slog y' ≤ slog (x' + y') := slog_mono (by linarith)
    have := slog_ge_one x'
    have := slog_ge_one y'
    have t1 : A * slog x' ≤ R * slog (x' + y') := mul_le_mul hAR s1 (by linarith) (by linarith)
    have t2 : B * slog y' ≤ R * slog (x' + y') := mul_le_mul hBR s2 (by linarith) (by linarith)
    linarith
  set u := C x' Δ
  set cy := C (2 * x') y'
  set s' := slog (x' + y')
  have hu : 0 ≤ u := C_nonneg1 hC hx' hΔ
  have hcy : 0 ≤ cy := C_nonneg hC y' (show 0 ≤ 2 * x' by linarith)
  have hs' : 1 ≤ s' := slog_ge_one _
  have hc2 : 0 ≤ C (2 * x) y := C_nonneg hC y (show 0 ≤ 2 * x by linarith)
  have hc2' : 0 ≤ C (2 * x) (max y' 1) := C_nonneg hC _ (show 0 ≤ 2 * x by linarith)
  unfold hfun
  set Cc : ℝ := 2 ^ (d + 1) * G ^ 2
  have hGCc : G ≤ Cc := by
    have : (1:ℝ) ≤ 2 ^ (d + 1) := one_le_pow₀ (by norm_num)
    have : G ≤ G ^ 2 := by nlinarith
    nlinarith
  have hAd : A ^ d ≤ R ^ (d + 1) :=
    (pow_le_pow_left₀ (by linarith) hAR d).trans (pow_le_pow_right₀ hR1 (by omega))
  have T1 : C x Δ ≤ Cc * R ^ (d + 1) * u := by
    calc C x Δ ≤ G * A ^ d * u := h1
      _ ≤ Cc * R ^ (d + 1) * u := by gcongr
  have T2 : slog (x + y) * C (2 * x) y ≤ Cc * R ^ (d + 1) * (s' * cy) := by
    have hBd : 0 ≤ G * B ^ d := by positivity
    calc slog (x + y) * C (2 * x) y ≤ (2 * R * s') * (G * B ^ d * (G * (2 * A) ^ d * cy)) := by
          apply mul_le_mul h4 (h2.trans (mul_le_mul_of_nonneg_left h3 hBd)) hc2
          positivity
      _ = Cc * R ^ (d + 1) * (s' * cy) := by rw [hRdef]; ring
  have : Cc * R ^ (d + 1) * (u + s' * cy) = Cc * R ^ (d + 1) * u + Cc * R ^ (d + 1) * (s' * cy) := by
    ring
  rw [this]
  linarith

lemma hfun_diag (hC : CostBound w O C) (hI : IndexEfficient g C) {Δ : ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hΔ : 1 ≤ Δ) :
    hfun C Δ x x ≤ (2 * G1 g * 2 ^ g.natDegree) * (C x Δ + slog x * C x x) := by
  unfold hfun
  set d := g.natDegree
  set G := G1 g
  have hG : 1 ≤ G := G1_ge_one g
  have hs : slog (x + x) ≤ 2 * slog x := by rw [← two_mul]; exact slog_two_mul hx
  have hc : C (2 * x) x ≤ G * 2 ^ d * C x x := by
    rw [C_max hC (2 * x), C_max hC x x]
    have := idx_bound hC hI (x := x) (x' := 2 * x) (ν := max x 1) hx (by linarith)
      (le_max_right _ _)
    refine this.trans ?_
    have hr : slog (2 * x) / slog x ≤ 2 := by
      rw [div_le_iff₀ (slog_pos _)]; exact slog_two_mul hx
    have hr0 : 0 ≤ slog (2 * x) / slog x :=
      div_nonneg (le_trans zero_le_one (slog_ge_one _)) (slog_pos _).le
    have := C_nonneg hC (max x 1) hx
    gcongr
  have h0 : 0 ≤ C x Δ := C_nonneg1 hC hx hΔ
  have h1 : 0 ≤ C x x := C_nonneg hC x hx
  have h2 : 0 ≤ C (2 * x) x := C_nonneg hC x (by linarith)
  have hsl := slog_ge_one x
  have hsl2 := slog_ge_one (x + x)
  have hCb : 1 ≤ 2 * G * 2 ^ d := by
    have : (1:ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num); nlinarith
  calc C x Δ + slog (x + x) * C (2 * x) x ≤ C x Δ + (2 * slog x) * (G * 2 ^ d * C x x) := by
        gcongr
    _ = C x Δ + (2 * G * 2 ^ d) * (slog x * C x x) := by ring
    _ ≤ (2 * G * 2 ^ d) * C x Δ + (2 * G * 2 ^ d) * (slog x * C x x) := by
        have := mul_le_mul_of_nonneg_right hCb h0; linarith
    _ = _ := by ring

end H
end F18

theorem solution (g : Polynomial ℝ) :
    ∃ K : ℝ, ∀ w : ℕ, 1 ≤ w → ∀ (O : CDFOracle) (C : ℝ → ℝ → ℝ), O.Valid →
      CostBound w O.toOracleAccess C → Efficient g C →
      ∀ M Δ : ℕ, 1 ≤ M → M ≤ Δ →
        ∫⁻ p, sampleRes w O.toOracleAccess M Δ Usage.time p ∂(stepMeasure M) ≤
          ENNReal.ofReal K *
            ∑' x : ℕ, ENNReal.ofReal (pmf O.F x * (C x Δ + slog x * C x x)) := by
  obtain ⟨K8, h8⟩ := theorem_5_8 g
  set d := g.natDegree with hd
  set G := F18.G1 g with hG
  have hG1 : 1 ≤ G := F18.G1_ge_one g
  set Cc : ℝ := 2 ^ (d + 1) * G ^ 2 with hCcdef
  have hCc : 1 ≤ Cc := by
    have : (1:ℝ) ≤ 2 ^ (d + 1) := one_le_pow₀ (by norm_num)
    have : 1 ≤ G ^ 2 := one_le_pow₀ hG1
    nlinarith
  obtain ⟨c, hc0, hc⟩ := lemma_C_1 Cc ((d + 1 : ℕ) : ℝ) hCc (by exact_mod_cast (by omega : 1 ≤ d + 1))
  set Cb : ℝ := 2 * G * 2 ^ d with hCbdef
  have hCb0 : 0 ≤ Cb := by positivity
  refine ⟨max K8 0 * c * Cb, ?_⟩
  intro w hw O C hO hCB hE M Δ hM hMΔ
  have hΔ1 : (1:ℝ) ≤ Δ := by exact_mod_cast (le_trans hM hMΔ)
  obtain ⟨hN, hlaw⟩ := Aux.sample_law w O hO M Δ hM
  have hK0 : 0 ≤ max K8 0 := le_max_right _ _
  -- Step 1: split along the fibres
  have hcover : (Set.univ : Set (ℕ × (ℕ → Bool))) ⊆
      (⋃ x, sampleEvent w O.toOracleAccess M Δ x) ∪
        {p | sampleOn w O.toOracleAccess M Δ p = none} := by
    intro p _
    cases hs : sampleOn w O.toOracleAccess M Δ p with
    | none => right; exact hs
    | some out => left; exact Set.mem_iUnion.mpr ⟨out.X, out, hs, rfl⟩
  have step1 : ∫⁻ p, sampleRes w O.toOracleAccess M Δ Usage.time p ∂(stepMeasure M) ≤
      ∑' x, ∫⁻ p in sampleEvent w O.toOracleAccess M Δ x,
        sampleRes w O.toOracleAccess M Δ Usage.time p ∂(stepMeasure M) := by
    calc ∫⁻ p, sampleRes w O.toOracleAccess M Δ Usage.time p ∂(stepMeasure M)
        = ∫⁻ p in Set.univ, sampleRes w O.toOracleAccess M Δ Usage.time p ∂(stepMeasure M) :=
          (setLIntegral_univ _).symm
      _ ≤ ∫⁻ p in (⋃ x, sampleEvent w O.toOracleAccess M Δ x) ∪
            {p | sampleOn w O.toOracleAccess M Δ p = none},
            sampleRes w O.toOracleAccess M Δ Usage.time p ∂(stepMeasure M) :=
          lintegral_mono_set hcover
      _ ≤ (∫⁻ p in (⋃ x, sampleEvent w O.toOracleAccess M Δ x),
            sampleRes w O.toOracleAccess M Δ Usage.time p ∂(stepMeasure M)) +
          ∫⁻ p in {p | sampleOn w O.toOracleAccess M Δ p = none},
            sampleRes w O.toOracleAccess M Δ Usage.time p ∂(stepMeasure M) :=
          lintegral_union_le _ _ _
      _ = ∫⁻ p in (⋃ x, sampleEvent w O.toOracleAccess M Δ x),
            sampleRes w O.toOracleAccess M Δ Usage.time p ∂(stepMeasure M) := by
          rw [setLIntegral_measure_zero _ _ hN, add_zero]
      _ ≤ _ := lintegral_iUnion_le _ _
  -- Step 2: each fibre via Theorem 5.8
  have step2 : ∀ x : ℕ, ∫⁻ p in sampleEvent w O.toOracleAccess M Δ x,
        sampleRes w O.toOracleAccess M Δ Usage.time p ∂(stepMeasure M) ≤
      ENNReal.ofReal (max K8 0) *
        ENNReal.ofReal (pmf O.F x * F18.hfun C Δ x (1 / pmf O.F x)) := by
    intro x
    rcases (F18.pmf_nonneg hO.cdf x).eq_or_lt with h0 | hpos
    · rw [setLIntegral_measure_zero _ _ (by rw [hlaw x, ← h0]; simp)]; exact bot_le
    · refine (h8 w hw O C hO hCB hE.1 M Δ hM hMΔ x hpos).trans ?_
      have hH : 0 ≤ F18.hfun C Δ x (1 / pmf O.F x) :=
        F18.hfun_nonneg hCB hΔ1 (Nat.cast_nonneg x)
      rw [hlaw x, ← ENNReal.ofReal_mul' hpos.le, ← ENNReal.ofReal_mul hK0]
      apply ENNReal.ofReal_le_ofReal
      change K8 * F18.hfun C Δ x (1 / pmf O.F x) * pmf O.F x ≤ _
      have : K8 * F18.hfun C Δ x (1 / pmf O.F x) ≤ max K8 0 * F18.hfun C Δ x (1 / pmf O.F x) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hH
      have := mul_le_mul_of_nonneg_right this hpos.le
      linarith
  -- Step 3: Lemma C.1
  have hC1 := hc (F18.hfun C Δ)
    (fun x y hx _ => F18.hfun_nonneg hCB hΔ1 hx)
    (fun x x' y hx hxx hy => F18.hfun_monox hCB hΔ1 hx hxx hy)
    (fun x y y' hx _ hyy => F18.hfun_monoy hCB hx hyy)
    (fun x y x' y' hx' hxx hy' hyy => by
      rw [Real.rpow_natCast]; exact F18.hfun_ratio hCB hE hΔ1 hx' hxx hy' hyy)
    (pmf O.F) (F18.pmf_nonneg hO.cdf) (F18.pmf_hasSum hO.cdf)
  have hdiag : ∀ x : ℕ, ENNReal.ofReal (pmf O.F x * F18.hfun C Δ x x) ≤
      ENNReal.ofReal Cb * ENNReal.ofReal (pmf O.F x * (C x Δ + slog x * C x x)) := by
    intro x
    rw [← ENNReal.ofReal_mul hCb0]
    apply ENNReal.ofReal_le_ofReal
    have := F18.hfun_diag hCB hE.2 (Nat.cast_nonneg x) hΔ1 (g := g)
    have hp := F18.pmf_nonneg hO.cdf x
    calc pmf O.F x * F18.hfun C Δ x x ≤ pmf O.F x * (Cb * (C x Δ + slog x * C x x)) :=
          mul_le_mul_of_nonneg_left this hp
      _ = _ := by ring
  calc ∫⁻ p, sampleRes w O.toOracleAccess M Δ Usage.time p ∂(stepMeasure M)
      ≤ ∑' x : ℕ, ENNReal.ofReal (max K8 0) *
          ENNReal.ofReal (pmf O.F x * F18.hfun C Δ x (1 / pmf O.F x)) :=
        step1.trans (ENNReal.tsum_le_tsum step2)
    _ = ENNReal.ofReal (max K8 0) *
          ∑' x : ℕ, ENNReal.ofReal (pmf O.F x * F18.hfun C Δ x (1 / pmf O.F x)) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (max K8 0) *
          (ENNReal.ofReal c * ∑' x : ℕ, ENNReal.ofReal (pmf O.F x * F18.hfun C Δ x x)) :=
        by gcongr
    _ ≤ ENNReal.ofReal (max K8 0) * (ENNReal.ofReal c * ∑' x : ℕ, (ENNReal.ofReal Cb *
          ENNReal.ofReal (pmf O.F x * (C x Δ + slog x * C x x)))) :=
        by gcongr with x; exact hdiag x
    _ = ENNReal.ofReal (max K8 0 * c * Cb) *
          ∑' x : ℕ, ENNReal.ofReal (pmf O.F x * (C x Δ + slog x * C x x)) := by
        rw [ENNReal.tsum_mul_left,
          ENNReal.ofReal_mul (p := max K8 0 * c) (q := Cb) (by positivity),
          ENNReal.ofReal_mul (p := max K8 0) (q := c) hK0]
        ring
