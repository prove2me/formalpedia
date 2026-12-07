-- Prove2me | solution 1 for ErrAmpOV.theorem_3_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T20:15:30.507309+00:00
-- url     : https://prove2.me/submissions/082e2e28-a765-4380-97c9-0d026735679b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_ad.hex_cf.Def_ErrAmpOV_SizeDecides
import Definitions.hex_ce.hex_61.Def_ErrAmpOV_ZPDecides
import Definitions.hex_38.hex_4c.Def_ErrAmpOV_OV
import Definitions.hex_cb.hex_01.Def_ErrAmpOV_LowDim
import Theorems.hex_fd.hex_b7.Thm_ErrAmpOV_theorem_3_2
import Theorems.hex_89.hex_72.Thm_ErrAmpOV_hardcode_random_string

set_option autoImplicit false

namespace ErrAmpOV.T31Lib
open Filter Topology

lemma sizeDecides_mono {ι : Type} (S S' : ℝ) (f : (ι → Bool) → Bool) (h : SizeDecides S f)
    (hS : S ≤ S') : SizeDecides S' f := by
  obtain ⟨C, hC, he⟩ := h
  exact ⟨C, hC.trans hS, he⟩

lemma ev_rpow_ge (e : ℝ) (he : 0 < e) (M : ℝ) : ∀ᶠ n : ℕ in atTop, M ≤ (n : ℝ) ^ e :=
  ((tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop M

lemma ev_d_pos (d : ℕ → ℕ) (hd : LowDim d) : ∀ᶠ n : ℕ in atTop, 1 ≤ d n := by
  filter_upwards [hd.1.eventually_ge_atTop 1] with n hn
  by_contra h
  push Not at h
  have : d n = 0 := by omega
  rw [this] at hn; simp at hn; linarith

lemma ev_d_small (d : ℕ → ℕ) (hd : LowDim d) :
    ∀ᶠ n : ℕ in atTop, (d n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 20) := by
  have h2 : ∀ᶠ n : ℕ in atTop, Real.log (d n) / Real.log n < 1 / 20 :=
    hd.2.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [h2, ev_d_pos d hd, eventually_ge_atTop 2] with n hn hd1 hn2
  have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hdpos : (0 : ℝ) < d n := by exact_mod_cast hd1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [div_lt_iff₀ hlogn] at hn
  rw [← Real.log_le_log_iff hdpos (by positivity), Real.log_rpow hnpos]
  linarith

theorem main (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1) (c : ℕ)
    (h : ∀ d : ℕ → ℕ, LowDim d → ∀ᶠ n : ℕ in Filter.atTop,
      ZPDecides (1 / 10) ((n : ℝ) ^ (2 - α) * (d n : ℝ) ^ c) (OV n (d n))) :
    ∀ d : ℕ → ℕ, LowDim d → ∀ᶠ n : ℕ in Filter.atTop,
      SizeDecides ((n : ℝ) ^ (2 - α / 4) * (d n : ℝ) ^ c) (OV n (d n)) := by
  have h32 := (ErrAmpOV.theorem_3_2 α hα₀ hα₁ c).1 (fun d hd => ⟨1, one_pos, by
    filter_upwards [h d hd] with n hn
    simpa using hn⟩)
  intro d hd
  obtain ⟨C, c', hC, hc', hev⟩ := h32 d hd (3 / 10) (by norm_num) (by norm_num)
  filter_upwards [hev, ev_d_pos d hd, ev_d_small d hd, eventually_ge_atTop 1,
    ev_rpow_ge (1 / 20) (by norm_num) (2 / c' + 1),
    ev_rpow_ge (α / 20) (by positivity) (C + 2)] with n hZP hd1 hds hn1 hq1 hq2
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set q := (n : ℝ) ^ ((1 : ℝ) / 20) with hq
  have hq0 : 0 < q := by positivity
  -- error bound
  have hcard : Fintype.card (Fin 2 × Fin n × Fin (d n)) = 2 * n * d n := by
    simp [Fintype.card_prod]; ring
  have herr : (2 : ℝ) ^ Fintype.card (Fin 2 × Fin n × Fin (d n)) *
      (2 : ℝ) ^ (-(c' * (n : ℝ) ^ (2 - 3 * (3 / 10 : ℝ)))) < 1 := by
    rw [hcard, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
    apply Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    have e1 : (n : ℝ) ^ (2 - 3 * (3 / 10 : ℝ)) = n * q * q := by
      rw [show (n : ℝ) * q * q = (n : ℝ) ^ (1 : ℝ) * q * q by rw [Real.rpow_one], hq,
        ← Real.rpow_add hnpos, ← Real.rpow_add hnpos]
      norm_num
    rw [e1]
    push_cast
    have h1 : (2 : ℝ) * n * d n ≤ 2 * n * q := by
      have := mul_le_mul_of_nonneg_left hds (by positivity : (0 : ℝ) ≤ 2 * n)
      linarith
    have h2 : c' * q ≥ 2 + c' := by
      have := mul_le_mul_of_nonneg_left hq1 hc'.le
      rw [mul_add, mul_div_cancel₀ _ hc'.ne', mul_one] at this; linarith
    have h3 : c' * (n * q * q) ≥ (2 + c') * (n * q) := by
      have := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ n * q)
      nlinarith
    nlinarith [mul_pos hc' (mul_pos hnpos hq0)]
  have hsize := ErrAmpOV.hardcode_random_string _ _ _ hZP herr
  apply sizeDecides_mono _ _ _ hsize
  -- size bound
  set P := (n : ℝ) ^ (2 - α * (3 / 10)) with hP
  set D := (d n : ℝ) ^ c with hD
  have hP1 : 1 ≤ P := Real.one_le_rpow hn1' (by nlinarith)
  have hD1 : 1 ≤ D := one_le_pow₀ (by exact_mod_cast hd1)
  have esplit : (n : ℝ) ^ (2 - α / 4) = P * (n : ℝ) ^ (α / 20) := by
    rw [hP, ← Real.rpow_add hnpos]; congr 1; ring
  rw [esplit]
  have hPD : 1 ≤ P * D := one_le_mul_of_one_le_of_one_le hP1 hD1
  calc C * P * D + 2 ≤ C * P * D + 2 * (P * D) := by linarith
    _ = (C + 2) * (P * D) := by ring
    _ ≤ (n : ℝ) ^ (α / 20) * (P * D) := mul_le_mul_of_nonneg_right hq2 (by positivity)
    _ = P * (n : ℝ) ^ (α / 20) * D := by ring

end ErrAmpOV.T31Lib

open ErrAmpOV in
theorem solution (α : ℝ) (hα₀ : 0 < α) (hα₁ : α < 1) (c : ℕ)
    (h : ∀ d : ℕ → ℕ, LowDim d → ∀ᶠ n : ℕ in Filter.atTop,
      ZPDecides (1 / 10) ((n : ℝ) ^ (2 - α) * (d n : ℝ) ^ c) (OV n (d n))) :
    ∀ d : ℕ → ℕ, LowDim d → ∀ᶠ n : ℕ in Filter.atTop,
      SizeDecides ((n : ℝ) ^ (2 - α / 4) * (d n : ℝ) ^ c) (OV n (d n)) :=
  ErrAmpOV.T31Lib.main α hα₀ hα₁ c h
