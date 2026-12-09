-- Prove2me | solution 1 for Helfgott.count_tail_windowG_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T09:46:19.935881+00:00
-- url     : https://prove2.me/submissions/ab1c397f-12aa-4270-bc05-c31f3ca7bcfc

import Mathlib
import Definitions.hex_7b.hex_bf.Def_Helfgott_Datum
import Definitions.hex_5a.hex_59.Def_Helfgott_ZeroRect
import Definitions.hex_b6.hex_1b.Def_Helfgott_Cor713CharError
import Definitions.hex_04.hex_0f.Def_Helfgott_Cor713ZetaError
import Theorems.hex_6a.hex_5c.Thm_Helfgott_sum_multRectD_le_book
open Complex Metric

namespace Helfgott

theorem norm_le_of_re_im {z : ℂ} {a b r : ℝ} (hr : 0 ≤ r) (ha : |z.re| ≤ a) (hb : |z.im| ≤ b)
    (habr : a ^ 2 + b ^ 2 ≤ r ^ 2) : ‖z‖ ≤ r := by
  have h2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h3 : z.re ^ 2 ≤ a ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have h4 : z.im ^ 2 ≤ b ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg z) hr (by norm_num : (2:ℕ) ≠ 0)).1 (by nlinarith)

theorem mem_line_window {u : ℂ} {h T0 : ℝ} (hh : 0 < h) {J : ℕ} (hJ : T0 < J * h) (hu : |u.im| ≤ T0) :
    ((((⌊u.im / h⌋ + J).toNat : ℕ) : ℝ) - J) * h ≤ u.im ∧
      u.im ≤ ((((⌊u.im / h⌋ + J).toNat : ℕ) : ℝ) - J + 1) * h := by
  have hb := abs_le.1 hu
  have hl : -(J : ℝ) < u.im / h := by rw [lt_div_iff₀ hh]; linarith
  have hfl1 : -(J : ℤ) ≤ ⌊u.im / h⌋ := by rw [Int.le_floor]; push_cast; linarith
  have hnn : 0 ≤ ⌊u.im / h⌋ + J := by linarith
  have hk : (((⌊u.im / h⌋ + J).toNat : ℕ) : ℤ) = ⌊u.im / h⌋ + J := Int.toNat_of_nonneg hnn
  have hkR : (((⌊u.im / h⌋ + J).toNat : ℕ) : ℝ) = (⌊u.im / h⌋ : ℝ) + J := by exact_mod_cast hk
  rw [hkR]
  constructor
  · have := Int.floor_le (u.im / h)
    have : (⌊u.im / h⌋ : ℝ) * h ≤ u.im := by rwa [le_div_iff₀ hh] at this
    nlinarith
  · have := Int.lt_floor_add_one (u.im / h)
    have : u.im < ((⌊u.im / h⌋ : ℝ) + 1) * h := by rwa [div_lt_iff₀ hh] at this
    nlinarith

theorem lt_Jl {T0 : ℝ} (_h : 0 ≤ T0) : T0 < Jl T0 * 3.48 := by
  unfold Jl; push_cast
  have := Nat.lt_floor_add_one (T0 / 3.48)
  rw [div_lt_iff₀ (by norm_num)] at this; linarith

theorem log_ratio_pos {r : ℝ} (hr : 0 < r) (hr10 : r < 10) : 0 < Real.log (10 / r) :=
  Real.log_pos (by rw [lt_div_iff₀ hr]; linarith)

theorem PolyDatum.log_pos {f : ℂ → ℂ} {B : ℝ → ℝ} {κ : ℝ} (hp : PolyDatum f B κ) (T : ℝ) :
    0 < Real.log (B T / 0.355) := by
  apply Real.log_pos; rw [lt_div_iff₀ (by norm_num)]; linarith [hp.B_ge T]

theorem PolyDatum.log_mono {f : ℂ → ℂ} {B : ℝ → ℝ} {κ : ℝ} (hp : PolyDatum f B κ) {T T' : ℝ}
    (h : |T| ≤ |T'|) : Real.log (B T / 0.355) ≤ Real.log (B T' / 0.355) :=
  Real.log_le_log (div_pos (by linarith [hp.B_ge T]) (by norm_num))
    (div_le_div_of_nonneg_right (hp.B_mono T T' h) (by norm_num))

end Helfgott

open Helfgott in
theorem solution {f : ℂ → ℂ} {B : ℝ → ℝ} {κ : ℝ} (hp : PolyDatum f B κ) {T T0 : ℝ}
    (hT0 : 0 < T0) (S : Finset ℂ)
    (hS : S ⊆ zerosRectD f T) (hre : ∀ u ∈ S, 0 < u.re ∧ u.re < 1) (him : ∀ u ∈ S, T0 < |u.im|)
    (k : ℕ) :
    ∑ u ∈ S.filter (fun u => ⌊(|u.im| - T0) / 4.4⌋₊ = k), (multRectD f T u : ℝ) ≤
      2 * Z3g B T0 + 2 * c3g κ T0 * (k + 1) := by
  set F := S.filter (fun u => ⌊(|u.im| - T0) / 4.4⌋₊ = k) with hF
  set c := T0 + ((k : ℝ) + 1 / 2) * 4.4 with hc
  have hL3 := log_ratio_pos (r := 3) (by norm_num) (by norm_num)
  have hpos : ∀ u ∈ F, (k : ℝ) * 4.4 ≤ |u.im| - T0 ∧ |u.im| - T0 < ((k : ℝ) + 1) * 4.4 := by
    intro u hu
    obtain ⟨huS, hk⟩ := Finset.mem_filter.1 hu
    have h0 : 0 ≤ (|u.im| - T0) / 4.4 := div_nonneg (by linarith [him u huS]) (by norm_num)
    have h1 := Nat.floor_le h0
    have h2 := Nat.lt_floor_add_one ((|u.im| - T0) / 4.4)
    rw [hk] at h1 h2
    constructor
    · rwa [le_div_iff₀ (by norm_num)] at h1
    · rwa [div_lt_iff₀ (by norm_num)] at h2
  have hcount : ∀ (F' : Finset ℂ), F' ⊆ F → ∀ c' : ℝ, |c'| = c →
      (∀ u ∈ F', ‖u - (2 + c' * I)‖ ≤ 3) →
        ∑ u ∈ F', (multRectD f T u : ℝ) ≤ Z3g B T0 + c3g κ T0 * (k + 1) := by
    intro F' hF' c' hc' hball
    have h1 := Helfgott.sum_multRectD_le_book hp F' ((hF'.trans (Finset.filter_subset _ _)).trans hS) c'
      (r := 3) (by norm_num) (by norm_num) hball
    have h2 : Real.log (B c' / 0.355) ≤ Real.log (B T0 / 0.355) + κ * (((k : ℝ) + 1 / 2) * 4.4) / T0 := by
      have e : Real.log (B c' / 0.355) ≤ Real.log (B (T0 + ((k : ℝ) + 1 / 2) * 4.4) / 0.355) := by
        apply hp.log_mono
        rw [hc', hc, abs_of_pos (by positivity : (0:ℝ) < T0 + ((k : ℝ) + 1 / 2) * 4.4)]
      exact e.trans (hp.growth T0 _ hT0 (by positivity))
    have h3 : κ * (((k : ℝ) + 1 / 2) * 4.4) / T0 ≤ κ * 4.4 / T0 * (k + 1) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hT0]
      have := hp.κ_nonneg
      nlinarith
    refine h1.trans ?_
    unfold Z3g c3g
    rw [div_add' _ _ _ hL3.ne', div_le_div_iff_of_pos_right hL3]
    rw [show κ * 4.4 / T0 / Real.log (10 / 3) * ((k : ℝ) + 1) * Real.log (10 / 3) =
      κ * 4.4 / T0 * (k + 1) by field_simp]
    linarith
  rw [← Finset.sum_filter_add_sum_filter_not F (fun u => 0 < u.im)]
  have hp' := hcount (F.filter fun u => 0 < u.im) (Finset.filter_subset _ _) c
    (abs_of_pos (by positivity)) (fun u hu => by
      obtain ⟨huF, him0⟩ := Finset.mem_filter.1 hu
      obtain ⟨hp1, hp2⟩ := hpos u huF
      obtain ⟨hr1, hr2⟩ := hre u (Finset.mem_filter.1 huF).1
      rw [abs_of_pos him0] at hp1 hp2
      refine norm_le_of_re_im (a := 2) (b := 2.2) (by norm_num) ?_ ?_ (by norm_num)
      · simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero]
        rw [abs_le]; constructor <;> linarith
      · simp only [Complex.sub_im, Complex.add_im, Complex.im_ofNat, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, zero_add]
        rw [abs_le]; constructor <;> linarith)
  have hn := hcount (F.filter fun u => ¬ 0 < u.im) (Finset.filter_subset _ _) (-c)
    (by rw [abs_neg, abs_of_pos (by positivity)]) (fun u hu => by
      obtain ⟨huF, him0⟩ := Finset.mem_filter.1 hu
      obtain ⟨hp1, hp2⟩ := hpos u huF
      obtain ⟨hr1, hr2⟩ := hre u (Finset.mem_filter.1 huF).1
      push Not at him0
      rw [abs_of_nonpos him0] at hp1 hp2
      refine norm_le_of_re_im (a := 2) (b := 2.2) (by norm_num) ?_ ?_ (by norm_num)
      · simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero]
        rw [abs_le]; constructor <;> linarith
      · simp only [Complex.sub_im, Complex.add_im, Complex.im_ofNat, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, zero_add]
        rw [abs_le]; constructor <;> linarith)
  linarith
