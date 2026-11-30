-- Prove2me | solution 1 for OnlineRealSampling.Exact.theorem_5_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:24:46.798887+00:00
-- url     : https://prove2.me/submissions/90b5c8ff-e63e-41a1-b081-4da6777251f5

import Mathlib
import Definitions.hex_d5.hex_23.Def_OnlineRealSampling_Exact_Algorithms
import Theorems.hex_c0.hex_08.Thm_OnlineRealSampling_Exact_proposition_5_7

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

lemma summable_S (d : ℕ) : Summable (fun j : ℕ => ((j:ℝ) + 1) ^ d / 2 ^ j) := by
  have h0 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) d
    (r := (1/2 : ℝ)) (by norm_num)
  have h1 := (summable_nat_add_iff 1).mpr h0
  have h2 := h1.mul_left 2
  refine h2.congr (fun j => ?_)
  push_cast
  rw [pow_succ]
  field_simp
  rw [← mul_pow]; norm_num

end F18

theorem solution (g : Polynomial ℝ) :
    ∃ K : ℝ, ∀ w : ℕ, 1 ≤ w → ∀ (O : CDFOracle) (C : ℝ → ℝ → ℝ), O.Valid →
      CostBound w O.toOracleAccess C → AccuracyEfficient g C →
      ∀ M Δ : ℕ, 1 ≤ M → M ≤ Δ → ∀ x : ℕ, 0 < pmf O.F x →
        ∫⁻ p in sampleEvent w O.toOracleAccess M Δ x,
            sampleRes w O.toOracleAccess M Δ Usage.time p ∂(stepMeasure M) ≤
          ENNReal.ofReal (K * (C x Δ + slog (x + 1 / pmf O.F x) * C (2 * x) (1 / pmf O.F x))) *
            stepMeasure M (sampleEvent w O.toOracleAccess M Δ x) := by
  obtain ⟨K7, h7⟩ := proposition_5_7
  set d := g.natDegree with hd
  set S : ℝ := ∑' j : ℕ, ((j:ℝ) + 1) ^ d / 2 ^ j with hS
  have hS0 : 0 ≤ S := tsum_nonneg (fun j => by positivity)
  set G := F18.G1 g with hG
  have hG1 : 1 ≤ G := F18.G1_ge_one g
  refine ⟨max K7 0 * G * (4 ^ d + S), ?_⟩
  intro w hw O C hO hCB hA M Δ hM hMΔ x hx
  have h := (h7 w hw O C hO hCB M Δ hM hMΔ x hx).1
  refine h.trans ?_
  gcongr ?_ * _
  set p := pmf O.F x with hp
  set q : ℝ := 1 / p with hq
  have hp1 : p ≤ 1 := F18.pmf_le_one hO.cdf x
  have hq1 : 1 ≤ q := by rw [hq, le_div_iff₀ hx]; linarith
  have hq0 : 0 ≤ q := by linarith
  have hx0 : (0:ℝ) ≤ x := Nat.cast_nonneg x
  have h2x0 : (0:ℝ) ≤ 2 * x := by positivity
  have hΔ1 : (1:ℝ) ≤ Δ := by exact_mod_cast (le_trans hM hMΔ)
  set c1 := C x Δ with hc1
  set c2 := C (2 * x) q with hc2
  have hc1n : 0 ≤ c1 := F18.C_nonneg1 hCB hx0 hΔ1
  have hc2n : 0 ≤ c2 := F18.C_nonneg1 hCB h2x0 hq1
  set s := slog (x + 1 / p) with hs
  have hs1 : 1 ≤ s := F18.slog_ge_one _
  -- the term C x (2Δ/p)
  set a := C x (2 * Δ / p) with ha_def
  have h2Δq : 2 * (Δ:ℝ) / p = 2 * Δ * q := by rw [hq]; ring
  have han : 0 ≤ a := F18.C_nonneg hCB _ hx0
  have ha : a ≤ G * 4 ^ d * (c1 + c2) := by
    rw [ha_def, h2Δq]
    have hν1 : 1 ≤ 2 * (Δ:ℝ) * q := by nlinarith
    rcases le_or_gt (2 * q) (Δ:ℝ) with hcase | hcase
    · have hle : 2 * (Δ:ℝ) * q ≤ (Δ:ℝ) ^ 2 := by nlinarith
      have h1 := hCB.mono_ν x _ _ hx0 hν1 hle
      have h2 := F18.acc_bound hCB hA hx0 hΔ1 (show (Δ:ℝ) ≤ Δ ^ 2 by nlinarith)
      have hr : slog ((Δ:ℝ) ^ 2) / slog Δ ≤ 2 := by
        rw [div_le_iff₀ (F18.slog_pos _)]; exact F18.slog_sq (by linarith)
      have hr0 : 0 ≤ slog ((Δ:ℝ) ^ 2) / slog Δ :=
        div_nonneg (le_trans zero_le_one (F18.slog_ge_one _)) (F18.slog_pos _).le
      have h3 : (slog ((Δ:ℝ) ^ 2) / slog Δ) ^ d ≤ 4 ^ d :=
        (pow_le_pow_left₀ hr0 hr d).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) d)
      calc C x (2 * Δ * q) ≤ C x ((Δ:ℝ) ^ 2) := h1
        _ ≤ G * (slog ((Δ:ℝ) ^ 2) / slog Δ) ^ d * c1 := h2
        _ ≤ G * 4 ^ d * c1 := by gcongr
        _ ≤ G * 4 ^ d * (c1 + c2) := by
          have : 0 ≤ G * 4 ^ d := by positivity
          nlinarith
    · have hle : 2 * (Δ:ℝ) * q ≤ 4 * q ^ 2 := by nlinarith
      have h1 := hCB.mono_ν x _ _ hx0 hν1 hle
      have h2 := F18.acc_bound hCB hA hx0 hq1 (show q ≤ 4 * q ^ 2 by nlinarith)
      have hr : slog (4 * q ^ 2) / slog q ≤ 4 := by
        rw [div_le_iff₀ (F18.slog_pos _)]; exact F18.slog_four_sq hq0
      have hr0 : 0 ≤ slog (4 * q ^ 2) / slog q :=
        div_nonneg (le_trans zero_le_one (F18.slog_ge_one _)) (F18.slog_pos _).le
      have h3 : (slog (4 * q ^ 2) / slog q) ^ d ≤ 4 ^ d := pow_le_pow_left₀ hr0 hr d
      have h4 : C x q ≤ c2 := hCB.mono_x x (2 * x) q hx0 (by linarith) hq1
      have hcq : 0 ≤ C x q := F18.C_nonneg1 hCB hx0 hq1
      calc C x (2 * Δ * q) ≤ C x (4 * q ^ 2) := h1
        _ ≤ G * (slog (4 * q ^ 2) / slog q) ^ d * C x q := h2
        _ ≤ G * 4 ^ d * C x q := by gcongr
        _ ≤ G * 4 ^ d * c2 := by gcongr
        _ ≤ G * 4 ^ d * (c1 + c2) := by
          have : 0 ≤ G * 4 ^ d := by positivity
          nlinarith
  -- the series
  have hT : ∑' j : ℕ, ENNReal.ofReal (C (2 * x) (2 ^ j / p) / 2 ^ j) ≤
      ENNReal.ofReal (G * c2 * S) := by
    have hterm : ∀ j : ℕ, C (2 * x) (2 ^ j / p) / 2 ^ j ≤ G * c2 * (((j:ℝ) + 1) ^ d / 2 ^ j) := by
      intro j
      have hj : (2:ℝ) ^ j / p = 2 ^ j * q := by rw [hq]; ring
      rw [hj]
      have hqq : q ≤ 2 ^ j * q := le_mul_of_one_le_left hq0 (one_le_pow₀ (by norm_num))
      have h2 := F18.acc_bound hCB hA h2x0 hq1 hqq
      have hr : slog (2 ^ j * q) / slog q ≤ (j:ℝ) + 1 := by
        rw [div_le_iff₀ (F18.slog_pos _)]; exact F18.slog_two_pow_mul hq0 j
      have hr0 : 0 ≤ slog (2 ^ j * q) / slog q :=
        div_nonneg (le_trans zero_le_one (F18.slog_ge_one _)) (F18.slog_pos _).le
      have h3 : (slog (2 ^ j * q) / slog q) ^ d ≤ ((j:ℝ) + 1) ^ d := pow_le_pow_left₀ hr0 hr d
      have h4 : C (2 * x) (2 ^ j * q) ≤ G * ((j:ℝ) + 1) ^ d * c2 :=
        h2.trans (by gcongr)
      rw [div_le_iff₀ (by positivity)]
      calc C (2 * x) (2 ^ j * q) ≤ G * ((j:ℝ) + 1) ^ d * c2 := h4
        _ = G * c2 * (((j:ℝ) + 1) ^ d / 2 ^ j) * 2 ^ j := by field_simp
    calc ∑' j : ℕ, ENNReal.ofReal (C (2 * x) (2 ^ j / p) / 2 ^ j)
        ≤ ∑' j : ℕ, ENNReal.ofReal (G * c2 * (((j:ℝ) + 1) ^ d / 2 ^ j)) :=
          ENNReal.tsum_le_tsum (fun j => ENNReal.ofReal_le_ofReal (hterm j))
      _ = ENNReal.ofReal (∑' j : ℕ, G * c2 * (((j:ℝ) + 1) ^ d / 2 ^ j)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
            ((F18.summable_S d).mul_left _)).symm
      _ = ENNReal.ofReal (G * c2 * S) := by rw [tsum_mul_left]
  -- assemble
  have hK7 : ENNReal.ofReal K7 ≤ ENNReal.ofReal (max K7 0) :=
    ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hK0 : 0 ≤ max K7 0 := le_max_right _ _
  calc ENNReal.ofReal K7 * (ENNReal.ofReal a + ENNReal.ofReal s *
        ∑' j : ℕ, ENNReal.ofReal (C (2 * x) (2 ^ j / p) / 2 ^ j))
      ≤ ENNReal.ofReal (max K7 0) * (ENNReal.ofReal a + ENNReal.ofReal s *
          ENNReal.ofReal (G * c2 * S)) := by gcongr
    _ = ENNReal.ofReal (max K7 0 * (a + s * (G * c2 * S))) := by
      rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add han (by positivity),
        ← ENNReal.ofReal_mul hK0]
    _ ≤ ENNReal.ofReal (max K7 0 * G * (4 ^ d + S) * (c1 + s * c2)) := by
      apply ENNReal.ofReal_le_ofReal
      have e1 : a + s * (G * c2 * S) ≤ G * (4 ^ d + S) * (c1 + s * c2) := by
        have h4 : (0:ℝ) ≤ 4 ^ d := by positivity
        have hGc2 : c2 ≤ s * c2 := by nlinarith
        have : G * 4 ^ d * c2 ≤ G * 4 ^ d * (s * c2) := by gcongr
        have : 0 ≤ G * S * c1 := by positivity
        nlinarith
      calc max K7 0 * (a + s * (G * c2 * S)) ≤ max K7 0 * (G * (4 ^ d + S) * (c1 + s * c2)) :=
            mul_le_mul_of_nonneg_left e1 hK0
        _ = _ := by ring
