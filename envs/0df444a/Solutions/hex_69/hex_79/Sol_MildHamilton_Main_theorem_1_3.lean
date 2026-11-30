-- Prove2me | solution 1 for MildHamilton.Main.theorem_1_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:29:18.187891+00:00
-- url     : https://prove2.me/submissions/54832406-0739-4dca-8287-fdb427ac46aa

import Mathlib
import Definitions.hex_03.hex_19.Def_ExplicitExpanders_Attach_IsNDLambda
import Theorems.hex_49.hex_4e.Thm_MildHamilton_Main_good_layout_exists
import Theorems.hex_ff.hex_24.Thm_MildHamilton_Main_assembly_from_layout

namespace MHx_MAIN

lemma log_ge (n : ℕ) (hn : 2 ≤ n) : (0.69 : ℝ) ≤ Real.log n := by
  have h2 : Real.log 2 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have := Real.log_two_gt_d9
  linarith

lemma stepA (N d L δ c : ℝ) (hN : 0 < N) (hdN : d ≤ N) (hd0 : 0 ≤ d) (hc0 : 0 < c)
    (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hL : 0.69 ≤ L) (hK : 10 ^ 21 * L ^ 3 ≤ c * δ ^ 6 * d) :
    ∃ m : ℕ, 10 ^ 10 * L ^ 2 * m ≤ c * δ ^ 3 * N ∧ 10 ^ 10 * L * N ≤ δ ^ 2 * (m * d) := by
  have hL0 : 0 < L := by linarith
  have hP : 0 < 10 ^ 10 * L ^ 2 := by positivity
  set a := c * δ ^ 3 * N / (10 ^ 10 * L ^ 2) with ha
  have hPa : 10 ^ 10 * L ^ 2 * a = c * δ ^ 3 * N := by rw [ha]; field_simp
  have h3 : δ ^ 3 ≤ 1 / 8 := by
    have := pow_le_pow_left₀ hδ0.le hδ2 3
    norm_num at this ⊢; linarith
  have h5 : δ ^ 5 ≤ 1 / 32 := by
    have := pow_le_pow_left₀ hδ0.le hδ2 5
    norm_num at this ⊢; linarith
  have h63 : 8 * δ ^ 6 ≤ δ ^ 3 := by
    have e : δ ^ 6 = δ ^ 3 * δ ^ 3 := by ring
    have := mul_le_mul_of_nonneg_left h3 (pow_pos hδ0 3).le
    rw [e]; linarith
  have h65 : 2 * δ ^ 6 ≤ δ ^ 5 := by
    have e : δ ^ 6 = δ ^ 5 * δ := by ring
    have := mul_le_mul_of_nonneg_left hδ2 (pow_pos hδ0 5).le
    rw [e]; linarith
  have hcd : 0 ≤ c * d := by positivity
  have hcN : 8 * (10 ^ 21 * L ^ 3) ≤ c * δ ^ 3 * N := by
    have h1 : c * δ ^ 3 * d ≤ c * δ ^ 3 * N := by
      apply mul_le_mul_of_nonneg_left hdN; positivity
    have h2 : 8 * (c * δ ^ 6 * d) ≤ c * δ ^ 3 * d := by
      have e1 : 8 * (c * δ ^ 6 * d) = (8 * δ ^ 6) * (c * d) := by ring
      have e2 : c * δ ^ 3 * d = δ ^ 3 * (c * d) := by ring
      rw [e1, e2]; exact mul_le_mul_of_nonneg_right h63 hcd
    linarith
  have ha8 : 8 * 10 ^ 11 * L ≤ a := by
    rw [ha, le_div_iff₀ hP]
    have : 8 * 10 ^ 11 * L * (10 ^ 10 * L ^ 2) = 8 * (10 ^ 21 * L ^ 3) := by ring
    linarith
  have ha0 : 0 ≤ a := by linarith
  have hM1 : (⌊a⌋₊ : ℝ) ≤ a := Nat.floor_le ha0
  have hM2 : a < ⌊a⌋₊ + 1 := Nat.lt_floor_add_one a
  have ha2M : a ≤ 2 * (⌊a⌋₊ : ℝ) := by linarith
  refine ⟨⌊a⌋₊, ?_, ?_⟩
  · calc 10 ^ 10 * L ^ 2 * (⌊a⌋₊ : ℝ) ≤ 10 ^ 10 * L ^ 2 * a := by gcongr
      _ = c * δ ^ 3 * N := hPa
  · set M := (⌊a⌋₊ : ℝ)
    have hlow : c * δ ^ 3 * N ≤ 2 * (10 ^ 10 * L ^ 2) * M := by
      rw [← hPa]
      have := mul_le_mul_of_nonneg_left ha2M hP.le
      linarith
    have hb : c * δ ^ 5 * d * N ≤ 2 * (10 ^ 10 * L ^ 2) * (δ ^ 2 * (M * d)) := by
      have := mul_le_mul_of_nonneg_right hlow (by positivity : (0:ℝ) ≤ δ ^ 2 * d)
      have e1 : c * δ ^ 3 * N * (δ ^ 2 * d) = c * δ ^ 5 * d * N := by ring
      have e2 : 2 * (10 ^ 10 * L ^ 2) * M * (δ ^ 2 * d) =
          2 * (10 ^ 10 * L ^ 2) * (δ ^ 2 * (M * d)) := by ring
      linarith
    have h4 : 2 * (10 ^ 21 * L ^ 3) * N ≤ c * δ ^ 5 * d * N := by
      apply mul_le_mul_of_nonneg_right _ hN.le
      have : 2 * (c * δ ^ 6 * d) ≤ c * δ ^ 5 * d := by
        have e1 : 2 * (c * δ ^ 6 * d) = (2 * δ ^ 6) * (c * d) := by ring
        have e2 : c * δ ^ 5 * d = δ ^ 5 * (c * d) := by ring
        rw [e1, e2]; exact mul_le_mul_of_nonneg_right h65 hcd
      linarith
    have h5 : 2 * (10 ^ 10 * L ^ 2) * (10 ^ 11 * L * N) ≤
        2 * (10 ^ 10 * L ^ 2) * (δ ^ 2 * (M * d)) := by
      have e : 2 * (10 ^ 10 * L ^ 2) * (10 ^ 11 * L * N) = 2 * (10 ^ 21 * L ^ 3) * N := by ring
      linarith
    have h6 := le_of_mul_le_mul_left h5 (by positivity)
    have : 0 ≤ L * N := by positivity
    linarith

lemma zpow_bound (δ x y : ℝ) (hδ : 0 < δ) (h : x ≤ δ ^ 2 * y) : δ ^ (-2 : ℤ) * x ≤ y := by
  have e : δ ^ (-2 : ℤ) = (δ ^ 2)⁻¹ := by rw [zpow_neg]; norm_cast
  rw [e]
  have hδ2 : 0 < δ ^ 2 := by positivity
  calc (δ ^ 2)⁻¹ * x ≤ (δ ^ 2)⁻¹ * (δ ^ 2 * y) := by gcongr
    _ = y := by field_simp

lemma ratio_le (A N X d : ℝ) (hN : 0 < N) (h : A * N ≤ X * d) : A ≤ X / N * d := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hN]; exact h

lemma D_le (L N X d δ : ℝ) (hN : 0 < N) (hδ : 0 < δ) (h : 10 ^ 10 * L * N ≤ δ ^ 2 * (X * d)) :
    10 ^ 10 * δ ^ (-2 : ℤ) * L ≤ X / N * d := by
  apply ratio_le _ _ _ _ hN
  have := zpow_bound δ _ _ hδ h
  calc 10 ^ 10 * δ ^ (-2 : ℤ) * L * N = δ ^ (-2 : ℤ) * (10 ^ 10 * L * N) := by ring
    _ ≤ X * d := this

lemma ceil_div_bounds (x k : ℝ) (hk : 0 < k) :
    x ≤ k * (⌈x / k⌉₊ : ℝ) ∧ k * (⌈x / k⌉₊ : ℝ) < x + k ∨ x < 0 := by
  by_cases hx : 0 ≤ x
  · left
    have h1 := Nat.le_ceil (x / k)
    have h2 := Nat.ceil_lt_add_one (div_nonneg hx hk.le)
    rw [div_le_iff₀ hk] at h1
    have h3 := mul_lt_mul_of_pos_left h2 hk
    have e : k * (x / k + 1) = x + k := by field_simp
    constructor <;> linarith
  · right; linarith

lemma B1 (N L δ c M D : ℝ) (hN : 0 < N) (hDN : D ≤ N) (hD0 : 0 ≤ D) (hM0 : 0 ≤ M)
    (hc1 : c ≤ 1) (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hL : 0.69 ≤ L)
    (hF1 : 10 ^ 10 * L ^ 2 * M ≤ c * δ ^ 3 * N) (hF3 : 10 ^ 10 * L * N ≤ δ ^ 2 * (M * D)) :
    10 ^ 5 ≤ δ * M ∧ 2 * 10 ^ 5 ≤ M ∧ 4 * 10 ^ 10 * (M * L ^ 2) ≤ δ * N ∧
      4 * 10 ^ 9 * M ≤ δ ^ 3 * N ∧ 10 ^ 10 * M ≤ δ * N ∧ 4 * 10 ^ 10 * L * N ≤ M * D := by
  have hδsq4 : δ ^ 2 ≤ 1 / 4 := by nlinarith
  have hδsq : δ ^ 2 ≤ δ / 2 := by nlinarith
  have hδ3 : δ ^ 3 ≤ δ / 4 := by
    have e : δ ^ 3 = δ * δ ^ 2 := by ring
    have := mul_le_mul_of_nonneg_left hδsq4 hδ0.le
    rw [e]; linarith
  have hL2 : (0.47 : ℝ) ≤ L ^ 2 := by nlinarith
  have hMD : M * D ≤ M * N := mul_le_mul_of_nonneg_left hDN hM0
  have hA : 10 ^ 10 * L * N ≤ δ ^ 2 * M * N := by
    have := mul_le_mul_of_nonneg_left hMD (by positivity : (0:ℝ) ≤ δ ^ 2)
    have e : δ ^ 2 * (M * N) = δ ^ 2 * M * N := by ring
    linarith
  have hB : 10 ^ 10 * L ≤ δ ^ 2 * M := le_of_mul_le_mul_right hA hN
  have hdM : δ ^ 2 * M ≤ δ / 2 * M := mul_le_mul_of_nonneg_right hδsq hM0
  have hF2 : 10 ^ 5 ≤ δ * M := by linarith
  have hδM : δ * M ≤ 1 / 2 * M := mul_le_mul_of_nonneg_right hδ2 hM0
  have hcδ3 : c * (δ ^ 3 * N) ≤ 1 * (δ ^ 3 * N) :=
    mul_le_mul_of_nonneg_right hc1 (by positivity)
  have hδ3N : δ ^ 3 * N ≤ δ / 4 * N := mul_le_mul_of_nonneg_right hδ3 hN.le
  have hL2M : 0.47 * M ≤ L ^ 2 * M := mul_le_mul_of_nonneg_right hL2 hM0
  have hMD4 : δ ^ 2 * (M * D) ≤ 1 / 4 * (M * D) :=
    mul_le_mul_of_nonneg_right hδsq4 (mul_nonneg hM0 hD0)
  refine ⟨hF2, by linarith, ?_, ?_, ?_, ?_⟩
  · have e : M * L ^ 2 = L ^ 2 * M := by ring
    rw [e]; linarith
  · linarith
  · linarith
  · linarith

lemma B_s (M L δ N s : ℝ) (hL : 0.69 ≤ L) (hM : 2 * 10 ^ 5 ≤ M)
    (hG1 : 4 * 10 ^ 10 * (M * L ^ 2) ≤ δ * N)
    (hs1 : 400 * M * L ≤ s) (hs2 : s < 400 * M * L + 1) :
    s ≤ 401 * (M * L) ∧ 10 ^ 7 * s ≤ δ * N ∧ M ≤ s ∧ 2 ≤ s := by
  have hM0 : 0 ≤ M := by linarith
  have hLM : 0.69 * M ≤ L * M := mul_le_mul_of_nonneg_right hL hM0
  have hML : 1 ≤ M * L := by linarith
  have hMLL : 0.69 * (M * L) ≤ M * L ^ 2 := by
    have := mul_le_mul_of_nonneg_left hL (by linarith : (0:ℝ) ≤ M * L)
    have e : M * L * L = M * L ^ 2 := by ring
    linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma B_mR (M L δ N c r : ℝ) (hL : 0.69 ≤ L) (hM : 2 * 10 ^ 5 ≤ M) (hr0 : 0 ≤ r)
    (hcd2 : c * δ ^ 2 ≤ 1) (hcd2p : 0 < c * δ ^ 2)
    (hF1 : 10 ^ 10 * L ^ 2 * M ≤ c * δ ^ 3 * N)
    (hr1 : 1000 * M * L ^ 2 ≤ c * δ ^ 2 * r) (hr2 : c * δ ^ 2 * r < 1000 * M * L ^ 2 + c * δ ^ 2) :
    10 ^ 10 * r ≤ 1001 * δ * N ∧ M ≤ r := by
  have hM0 : 0 ≤ M := by linarith
  have hL2 : (0.47 : ℝ) ≤ L ^ 2 := by nlinarith
  have hL2M : 0.47 * M ≤ L ^ 2 * M := mul_le_mul_of_nonneg_right hL2 hM0
  have hr3 : c * δ ^ 2 * r ≤ 1 * r := mul_le_mul_of_nonneg_right hcd2 hr0
  constructor
  · have h1 : c * δ ^ 2 * (10 ^ 10 * r) ≤ c * δ ^ 2 * (1001 * δ * N) := by
      have e1 : c * δ ^ 2 * (10 ^ 10 * r) = 10 ^ 10 * (c * δ ^ 2 * r) := by ring
      have e2 : c * δ ^ 2 * (1001 * δ * N) = 1001 * (c * δ ^ 3 * N) := by ring
      rw [e1, e2]; linarith
    exact le_of_mul_le_mul_left h1 hcd2p
  · linarith

lemma B_mQ (M δ N q : ℝ) (hN : 0 < N) (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hq0 : 0 ≤ q)
    (hG3 : 4 * 10 ^ 9 * M ≤ δ ^ 3 * N) (hq1 : 23 * M ≤ δ * q) (hq2 : δ * q < 23 * M + δ)
    (hM : 2 * 10 ^ 5 ≤ M) :
    10 ^ 8 * q ≤ δ * N ∧ M ≤ q := by
  have hδsq : δ ^ 2 ≤ δ / 2 := by nlinarith
  have h1 : δ * (4 * 10 ^ 9 * q) ≤ δ * (24 * δ ^ 2 * N) := by
    have e1 : δ * (4 * 10 ^ 9 * q) = 4 * 10 ^ 9 * (δ * q) := by ring
    have e2 : δ * (24 * δ ^ 2 * N) = 24 * (δ ^ 3 * N) := by ring
    rw [e1, e2]; linarith
  have h2 := le_of_mul_le_mul_left h1 hδ0
  have h3 : δ ^ 2 * N ≤ δ / 2 * N := mul_le_mul_of_nonneg_right hδsq hN.le
  have h4 : δ * q ≤ 1 / 2 * q := mul_le_mul_of_nonneg_right hδ2 hq0
  constructor <;> linarith

lemma B_h (M S N δ h : ℝ) (hN : 0 < N) (hM0 : 0 ≤ M) (hδ2 : δ ≤ 1 / 2)
    (hSN : 10 ^ 6 * S ≤ δ * N) (hh1 : 2 * M * S ≤ N * (h - 1)) (hh2 : N * h < 2 * M * S + 2 * N)
    (hF2 : 10 ^ 5 ≤ δ * M) :
    2 * M * S ≤ N * h ∧ 10 ^ 4 * h ≤ δ * M ∧ h ≤ M := by
  have e1 : N * (h - 1) = N * h - N := by ring
  have hx1 : M * (10 ^ 6 * S) ≤ M * (δ * N) := mul_le_mul_of_nonneg_left hSN hM0
  have hx2 : N * 10 ^ 5 ≤ N * (δ * M) := mul_le_mul_of_nonneg_left hF2 hN.le
  have h3 : N * (10 ^ 4 * h) ≤ N * (δ * M) := by
    have e2 : M * (10 ^ 6 * S) = 10 ^ 6 * (M * S) := by ring
    have e3 : M * (δ * N) = N * (δ * M) := by ring
    have e4 : N * (10 ^ 4 * h) = 10 ^ 4 * (N * h) := by ring
    have e5 : 2 * M * S = 2 * (M * S) := by ring
    rw [e4]; linarith
  have h4 := le_of_mul_le_mul_left h3 hN
  have hδM : δ * M ≤ 1 / 2 * M := mul_le_mul_of_nonneg_right hδ2 hM0
  refine ⟨by linarith, h4, by linarith⟩

lemma B_T (N X M T S h : ℝ) (hN : 0 < N) (hT0 : 0 ≤ T) (hS0 : 0 ≤ S)
    (hT2 : N - X < T * M + M) (hXN4 : X + M ≤ N / 2) (hh1 : 2 * M * S ≤ N * h) :
    N / 2 ≤ T * M ∧ S ≤ T * h := by
  have hTM : N / 2 ≤ T * M := by linarith
  refine ⟨hTM, ?_⟩
  have h1 : T * (2 * M * S) ≤ T * (N * h) := mul_le_mul_of_nonneg_left hh1 hT0
  have h2 : N / 2 * S ≤ T * M * S := mul_le_mul_of_nonneg_right hTM hS0
  have h3 : N * S ≤ N * (T * h) := by
    have e1 : T * (2 * M * S) = 2 * (T * M * S) := by ring
    have e2 : T * (N * h) = N * (T * h) := by ring
    have e3 : N / 2 * S = (N * S) / 2 := by ring
    linarith
  exact le_of_mul_le_mul_left h3 hN

lemma C_key (M s L c δ r : ℝ) (hL : 0.69 ≤ L) (hM0 : 0 ≤ M) (hs : s ≤ 401 * (M * L))
    (hr : 1000 * M * L ^ 2 ≤ c * δ ^ 2 * r) : (3 * M + 2 * s) * L ≤ c * δ ^ 2 * r := by
  have hL0 : 0 ≤ L := by linarith
  have h1 : s * L ≤ 401 * (M * L) * L := mul_le_mul_of_nonneg_right hs hL0
  have h2 : 3 * (M * L) ≤ 198 * (M * L) * L := by
    have hML0 : 0 ≤ M * L := mul_nonneg hM0 hL0
    have := mul_le_mul_of_nonneg_left hL hML0
    linarith
  have e : (3 * M + 2 * s) * L = 3 * (M * L) + 2 * (s * L) := by ring
  have e2 : M * L * L = M * L ^ 2 := by ring
  rw [e]
  have e3 : 401 * (M * L) * L = 401 * (M * L ^ 2) := by rw [mul_assoc, e2]
  have e4 : 198 * (M * L) * L = 198 * (M * L ^ 2) := by rw [mul_assoc, e2]
  linarith

lemma C_cr (M s L c δ r D N : ℝ) (hN : 0 < N) (hD0 : 0 ≤ D)
    (key : (3 * M + 2 * s) * L ≤ c * δ ^ 2 * r) :
    (3 * (M / N * D) + 2 * (s / N * D)) * L ≤ c * δ ^ 2 * (r / N * D) := by
  have hdn0 : 0 ≤ D / N := div_nonneg hD0 hN.le
  have := mul_le_mul_of_nonneg_right key hdn0
  calc (3 * (M / N * D) + 2 * (s / N * D)) * L = (3 * M + 2 * s) * L * (D / N) := by ring
    _ ≤ c * δ ^ 2 * r * (D / N) := this
    _ = c * δ ^ 2 * (r / N * D) := by ring

lemma C_frac (M h s r S N δ : ℝ) (hN : 0 < N) (hδ0 : 0 < δ) (hM : 1 ≤ M) (hh0 : 0 ≤ h)
    (hS : s + 2 * r + M ≤ S) (hhM : h ≤ M) (hMS : M ≤ S) (hSN : 10 ^ 6 * S ≤ δ * N)
    (hhδ : 10 ^ 4 * h ≤ δ * M) :
    δ / 10000 + (3 * (M + h) + s + 2 * r) / N + h / (M + h) ≤ δ / 3100 := by
  have h1 : (3 * (M + h) + s + 2 * r) / N ≤ 6 * δ / 10 ^ 6 := by
    rw [div_le_iff₀ hN]
    have e : 6 * δ / 10 ^ 6 * N = 6 * (δ * N) / 10 ^ 6 := by ring
    rw [e]; linarith
  have h2 : h / (M + h) ≤ δ / 10 ^ 4 := by
    rw [div_le_iff₀ (by linarith)]
    have : δ * M ≤ δ * (M + h) := mul_le_mul_of_nonneg_left (by linarith) hδ0.le
    have e : δ / 10 ^ 4 * (M + h) = δ * (M + h) / 10 ^ 4 := by ring
    rw [e]; linarith
  linarith

lemma C_log (L N M D δ : ℝ) (hN : 0 < N) (hL : 0.69 ≤ L) (hδ2 : δ ≤ 1 / 2)
    (hMD0 : 0 ≤ M * D) (hF3 : 10 ^ 10 * L * N ≤ δ ^ 2 * (M * D)) (hδ0 : 0 < δ) :
    2 * L + 2 ≤ δ * (M / N * D) / 200 := by
  have hδsq : δ ^ 2 ≤ δ / 2 := by nlinarith
  have h1 : δ ^ 2 * (M * D) ≤ δ / 2 * (M * D) := mul_le_mul_of_nonneg_right hδsq hMD0
  rw [show δ * (M / N * D) / 200 = (δ * (M * D) / 200) / N by ring, le_div_iff₀ hN]
  have hLN : 0.69 * N ≤ L * N := mul_le_mul_of_nonneg_right hL hN.le
  have e : δ / 2 * (M * D) = (δ * (M * D)) / 2 := by ring
  have e2 : (2 * L + 2) * N = 2 * (L * N) + 2 * N := by ring
  have e3 : 10 ^ 10 * L * N = 10 ^ 10 * (L * N) := by ring
  rw [e2]; linarith

lemma C_logs (M h s L : ℝ) (hM0 : 0 ≤ M) (hh0 : 0 ≤ h) (hhM : h ≤ M) (hls0 : 0 < Real.log s)
    (hls : Real.log s ≤ L) (hs1 : 400 * M * L ≤ s) : M + h ≤ s / (100 * Real.log s) := by
  rw [le_div_iff₀ (by positivity)]
  have h1 : (M + h) * (100 * Real.log s) ≤ (M + h) * (100 * L) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 : (M + h) * L ≤ (2 * M) * L := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have e1 : (M + h) * (100 * L) = 100 * ((M + h) * L) := by ring
  have e2 : 2 * M * L = 2 * (M * L) := by ring
  have e3 : 400 * M * L = 400 * (M * L) := by ring
  have hML0 : 0 ≤ M * L := mul_nonneg hM0 (by linarith)
  linarith

lemma stepB (n d m : ℕ) (c δ : ℝ) (hn : 2 ≤ n) (hdn : d ≤ n) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hF1 : 10 ^ 10 * Real.log n ^ 2 * m ≤ c * δ ^ 3 * n)
    (hF3 : 10 ^ 10 * Real.log n * n ≤ δ ^ 2 * (m * d)) :
    ∃ s mR mQ h T : ℕ,
      s + 2 * mR + 2 * mQ + 2 * m + 2 * h + T * m ≤ n ∧ 1 ≤ T ∧ 16 ≤ n ∧ 2 ≤ m ∧ 2 ≤ mR ∧
      2 ≤ mQ ∧
      (m : ℝ) / n ≤ δ / 100 ∧ (mR : ℝ) / n ≤ δ / 100 ∧ (mQ : ℝ) / n ≤ δ / 100 ∧
      10 ^ 10 * δ ^ (-2 : ℤ) * Real.log n ≤ (m : ℝ) / n * d ∧
      10 ^ 10 * δ ^ (-2 : ℤ) * Real.log n ≤ (mR : ℝ) / n * d ∧
      10 ^ 10 * δ ^ (-2 : ℤ) * Real.log n ≤ (mQ : ℝ) / n * d ∧
      10 ^ 4 * Real.log n ≤ (s : ℝ) / n * d ∧
      (h : ℝ) ≤ δ * m / 2000 ∧
      1 ≤ h ∧
      ((m + h : ℕ) : ℝ) ≤ s / (100 * Real.log s) ∧
      134 ≤ (s : ℝ) / n * d ∧
      4 * mR ≤ n ∧
      (3 * ((m : ℝ) / n * d) + 2 * ((s : ℝ) / n * d)) * Real.log n ≤
        c * δ ^ 2 * ((mR : ℝ) / n * d) ∧
      11 * ((m + h : ℕ) : ℝ) ≤ δ * mQ ∧
      n ≤ (T + 2) * (m + h) ∧
      2 * (3 * (m + h) + s + 2 * mR) ≤ n ∧
      δ / 10000 + ((3 * (m + h) + s + 2 * mR : ℕ) : ℝ) / n + (h : ℝ) / (m + h) ≤ δ / 3100 ∧
      2 * Real.log n + 2 ≤ δ * ((m : ℝ) / n * d) / 200 := by
  have hL : (0.69 : ℝ) ≤ Real.log n := log_ge n hn
  have hL0 : (0 : ℝ) ≤ Real.log n := by linarith
  have hN : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hDN : (d : ℝ) ≤ n := by exact_mod_cast hdn
  have hD0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hM0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hδn : δ * n ≤ 1 / 2 * n := mul_le_mul_of_nonneg_right hδ2 hN.le
  have hδn0 : 0 ≤ δ * n := mul_nonneg hδ0.le hN.le
  obtain ⟨hF2, hMbig, hG1, hG3, hG4, hMd⟩ :=
    B1 n (Real.log n) δ c m d hN hDN hD0 hM0 hc1 hδ0 hδ2 hL hF1 hF3
  have hcd2p : 0 < c * δ ^ 2 := by positivity
  have hcd2 : c * δ ^ 2 ≤ 1 := by
    have h1 : δ ^ 2 ≤ 1 / 4 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right hc1 (sq_nonneg δ)
    linarith only [h1, h2]
  -- s
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = ⌈400 * (m : ℝ) * Real.log n⌉₊ := ⟨_, rfl⟩
  have hs1 : 400 * (m : ℝ) * Real.log n ≤ s := hs ▸ Nat.le_ceil _
  have hs2 : (s : ℝ) < 400 * (m : ℝ) * Real.log n + 1 :=
    hs ▸ Nat.ceil_lt_add_one (mul_nonneg (by positivity) hL0)
  obtain ⟨hs401, hsN, hsM, hs2r⟩ := B_s m (Real.log n) δ n s hL hMbig hG1 hs1 hs2
  -- mR
  obtain ⟨mR, hmR⟩ : ∃ r : ℕ, r = ⌈1000 * (m : ℝ) * Real.log n ^ 2 / (c * δ ^ 2)⌉₊ := ⟨_, rfl⟩
  have hmRb : 1000 * (m : ℝ) * Real.log n ^ 2 ≤ c * δ ^ 2 * mR ∧
      c * δ ^ 2 * mR < 1000 * (m : ℝ) * Real.log n ^ 2 + c * δ ^ 2 := by
    rcases ceil_div_bounds (1000 * (m : ℝ) * Real.log n ^ 2) (c * δ ^ 2) hcd2p with h | h
    · rw [hmR]; exact h
    · exfalso
      have : (0:ℝ) ≤ 1000 * (m : ℝ) * Real.log n ^ 2 := by positivity
      linarith only [h, this]
  have hmR0 : (0 : ℝ) ≤ mR := Nat.cast_nonneg _
  obtain ⟨hmRN, hmRM⟩ := B_mR m (Real.log n) δ n c mR hL hMbig hmR0 hcd2 hcd2p
    hF1 hmRb.1 hmRb.2
  -- mQ
  obtain ⟨mQ, hmQ⟩ : ∃ q : ℕ, q = ⌈23 * (m : ℝ) / δ⌉₊ := ⟨_, rfl⟩
  have hmQb : 23 * (m : ℝ) ≤ δ * mQ ∧ δ * mQ < 23 * (m : ℝ) + δ := by
    rcases ceil_div_bounds (23 * (m : ℝ)) δ hδ0 with h | h
    · rw [hmQ]; exact h
    · exfalso; linarith only [h, hM0]
  have hmQ0 : (0 : ℝ) ≤ mQ := Nat.cast_nonneg _
  obtain ⟨hmQN, hmQM⟩ := B_mQ m δ n mQ hN hδ0 hδ2 hmQ0 hG3 hmQb.1 hmQb.2 hMbig
  -- S
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  obtain ⟨S, hS⟩ : ∃ S : ℕ, S = s + 2 * mR + 2 * mQ + m := ⟨_, rfl⟩
  have hSR : (S : ℝ) = s + 2 * mR + 2 * mQ + m := by rw [hS]; push_cast; ring
  have hSN : 10 ^ 6 * (S : ℝ) ≤ δ * n := by
    rw [hSR]; linarith only [hsN, hmRN, hmQN, hG4, hδn0]
  have hS0 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
  -- h
  obtain ⟨h, hh⟩ : ∃ h : ℕ, h = ⌈2 * (m : ℝ) * S / n⌉₊ + 1 := ⟨_, rfl⟩
  have hhb : 2 * (m : ℝ) * S ≤ n * ((h : ℝ) - 1) ∧ (n : ℝ) * h < 2 * (m : ℝ) * S + 2 * n := by
    have e : (h : ℝ) = (⌈2 * (m : ℝ) * S / n⌉₊ : ℝ) + 1 := by rw [hh]; push_cast; ring
    rcases ceil_div_bounds (2 * (m : ℝ) * S) n hN with h' | h'
    · rw [e]
      have e1 : (n : ℝ) * ((⌈2 * (m : ℝ) * S / n⌉₊ : ℝ) + 1 - 1) =
          n * (⌈2 * (m : ℝ) * S / n⌉₊ : ℝ) := by ring
      have e2 : (n : ℝ) * ((⌈2 * (m : ℝ) * S / n⌉₊ : ℝ) + 1) =
          n * (⌈2 * (m : ℝ) * S / n⌉₊ : ℝ) + n := by ring
      rw [e1, e2]
      exact ⟨h'.1, by linarith only [h'.2]⟩
    · exfalso
      have : (0:ℝ) ≤ 2 * (m : ℝ) * S := by positivity
      linarith only [h', this]
  obtain ⟨hh1', hhδ, hhM⟩ := B_h m S n δ h hN hM0 hδ2 hSN hhb.1 hhb.2 hF2
  have hh1n : 1 ≤ h := by rw [hh]; omega
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  -- X and T
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = S + m + 2 * h := ⟨_, rfl⟩
  have hXR : (X : ℝ) = S + m + 2 * h := by rw [hX]; push_cast; ring
  have hXN4 : (X : ℝ) + m ≤ n / 2 := by
    rw [hXR]; linarith only [hSN, hG4, hhM, hδn, hN, hδn0]
  have hXn : X ≤ n := by
    have : (X : ℝ) ≤ n := by linarith only [hXN4, hM0, hN]
    exact_mod_cast this
  have hm0 : 0 < m := by
    have : (0 : ℝ) < m := by linarith only [hMbig]
    exact_mod_cast this
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = (n - X) / m := ⟨_, rfl⟩
  have hT1n : T * m ≤ n - X := hT ▸ Nat.div_mul_le_self _ _
  have hT2n : n - X < T * m + m := hT ▸ Nat.lt_div_mul_add hm0
  have hT2 : (n : ℝ) - X < (T : ℝ) * m + m := by
    have : ((n - X : ℕ) : ℝ) < ((T * m + m : ℕ) : ℝ) := by exact_mod_cast hT2n
    push_cast [hXn] at this; linarith only [this]
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  obtain ⟨hTM, hTh⟩ := B_T n X m T S h hN hT0 hS0 hT2 hXN4 hh1'
  have hTpos : 1 ≤ T := by
    rcases Nat.eq_zero_or_pos T with h0 | h0
    · exfalso; rw [h0] at hTM; push_cast at hTM; linarith only [hTM, hN]
    · exact h0
  -- logs
  have hsn : s ≤ n := by
    have : (s : ℝ) ≤ n := by linarith only [hsN, hδn, hN]
    exact_mod_cast this
  have hs2n : 1 < s := by
    have : (1 : ℝ) < s := by linarith only [hs2r]
    exact_mod_cast this
  have hlogs0 : 0 < Real.log s := Real.log_pos (by exact_mod_cast hs2n)
  have hlogs : Real.log s ≤ Real.log n := Real.log_le_log (by positivity) (by exact_mod_cast hsn)
  have hMd' : 4 * 10 ^ 10 * Real.log n * n ≤ (s : ℝ) * d := by
    have := mul_le_mul_of_nonneg_right hsM hD0; linarith only [this, hMd]
  have hLN : 0.69 * (n : ℝ) ≤ Real.log n * n := mul_le_mul_of_nonneg_right hL hN.le
  refine ⟨s, mR, mQ, h, T, ?_, hTpos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hh1n, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hP := hT1n
    rw [hX, hS] at hP
    have hX' := hXn
    rw [hX, hS] at hX'
    generalize T * m = P at hP ⊢
    omega
  · have : (16 : ℝ) ≤ n := by linarith only [hG4, hMbig, hδn]
    exact_mod_cast this
  · have : (2 : ℝ) ≤ m := by linarith only [hMbig]
    exact_mod_cast this
  · have : (2 : ℝ) ≤ mR := by linarith only [hmRM, hMbig]
    exact_mod_cast this
  · have : (2 : ℝ) ≤ mQ := by linarith only [hmQM, hMbig]
    exact_mod_cast this
  · rw [div_le_iff₀ hN]; linarith only [hG4, hδn0]
  · rw [div_le_iff₀ hN]; linarith only [hmRN, hδn0]
  · rw [div_le_iff₀ hN]; linarith only [hmQN, hδn0]
  · exact D_le _ _ _ _ δ hN hδ0 hF3
  · apply D_le _ _ _ _ δ hN hδ0
    have h1 := mul_le_mul_of_nonneg_right hmRM hD0
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ δ ^ 2)
    linarith only [h2, hF3]
  · apply D_le _ _ _ _ δ hN hδ0
    have h1 := mul_le_mul_of_nonneg_right hmQM hD0
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ δ ^ 2)
    linarith only [h2, hF3]
  · apply ratio_le _ _ _ _ hN
    linarith only [hMd', hLN, hN]
  · linarith only [hhδ]
  · push_cast
    exact C_logs m h s (Real.log n) hM0 hh0 hhM hlogs0 hlogs hs1
  · apply ratio_le _ _ _ _ hN
    linarith only [hMd', hLN]
  · have : ((4 * mR : ℕ) : ℝ) ≤ n := by push_cast; linarith only [hmRN, hδn, hN]
    exact_mod_cast this
  · exact C_cr _ _ _ _ _ _ _ _ hN hD0 (C_key _ _ _ _ _ _ hL hM0 hs401 hmRb.1)
  · push_cast; linarith only [hmQb.1, hhM, hM0]
  · have : (n : ℝ) ≤ ((T + 2) * (m + h) : ℕ) := by
      push_cast
      have e : ((T : ℝ) + 2) * (m + h) = T * m + 2 * m + T * h + 2 * h := by ring
      rw [e]
      linarith only [hT2, hXR, hTh]
    exact_mod_cast this
  · have : ((2 * (3 * (m + h) + s + 2 * mR) : ℕ) : ℝ) ≤ n := by
      push_cast; linarith only [hSN, hSR, hhM, hδn, hN, hmQ0, hM0]
    exact_mod_cast this
  · push_cast
    exact C_frac m h s mR S n δ hN hδ0 (by linarith only [hMbig]) hh0
      (by rw [hSR]; linarith only [hmQ0]) hhM
      (by rw [hSR]; linarith only [hs0, hmR0, hmQ0]) hSN hhδ
  · exact C_log _ _ _ _ _ hN hL hδ2 (mul_nonneg hM0 hD0) hF3 hδ0

end MHx_MAIN

open MildHamilton.Main in
theorem solution :
    ∃ C : ℝ, 0 < C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
        [DecidableRel G.Adj] (n d : ℕ) (lam δ : ℝ),
        ExplicitExpanders.Attach.IsNDLambda G n d lam → 0 < δ → δ < 1 → lam ≤ (1 - δ) * d →
        C * δ ^ (-6 : ℤ) * Real.log n ^ 3 ≤ d → G.IsHamiltonian := by
  obtain ⟨c, hc, hasm⟩ := assembly_from_layout
  have hc'0 : 0 < min c 1 := lt_min hc one_pos
  have hc'1 : min c 1 ≤ 1 := min_le_right _ _
  have hc'c : min c 1 ≤ c := min_le_left _ _
  refine ⟨64 * 10 ^ 21 / min c 1, by positivity, ?_⟩
  intro V _ _ _ G _ n d lam δ hG hδ0 hδ1 hlam hC
  have hcard : Fintype.card V = n := hG.2.1
  have hreg : G.IsRegularOfDegree d := hG.1
  subst hcard
  by_cases hn1 : Fintype.card V = 1
  · intro h; exact absurd hn1 h
  have hn2 : 2 ≤ Fintype.card V := by
    have : 0 < Fintype.card V := Fintype.card_pos
    omega
  have hdn : d ≤ Fintype.card V := by
    obtain ⟨v⟩ := ‹Nonempty V›
    have := G.degree_lt_card_verts v
    rw [hreg v] at this; omega
  set c' := min c 1 with hc'
  set δ' := min δ (1 / 2) with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ0 (by norm_num)
  have hδ'2 : δ' ≤ 1 / 2 := min_le_right _ _
  have hδ'δ : δ' ≤ δ := min_le_left _ _
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have hlam' : lam ≤ (1 - δ') * d := by
    have := mul_le_mul_of_nonneg_right (by linarith : 1 - δ ≤ 1 - δ') hd0
    linarith
  set L := Real.log (Fintype.card V : ℝ) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Fintype.card V))
  have h64 : δ ^ 6 / 64 ≤ δ' ^ 6 := by
    rcases min_cases δ (1 / 2) with ⟨h1, _⟩ | ⟨h1, h2⟩
    · rw [← hδ', ] at h1; rw [h1]
      have : 0 ≤ δ ^ 6 := by positivity
      linarith
    · rw [← hδ'] at h1; rw [h1]
      have : δ ^ 6 ≤ 1 := pow_le_one₀ hδ0.le hδ1.le
      norm_num; linarith
  have hK : 10 ^ 21 * L ^ 3 ≤ c' * δ' ^ 6 * d := by
    have e6 : δ ^ (-6 : ℤ) = (δ ^ 6)⁻¹ := by rw [zpow_neg]; norm_cast
    rw [e6] at hC
    have h1 := mul_le_mul_of_nonneg_left hC (by positivity : (0:ℝ) ≤ c' * δ ^ 6 / 64)
    have e : c' * δ ^ 6 / 64 * (64 * 10 ^ 21 / c' * (δ ^ 6)⁻¹ * L ^ 3) = 10 ^ 21 * L ^ 3 := by
      field_simp
    have h2 : c' * δ ^ 6 / 64 * d ≤ c' * δ' ^ 6 * d := by
      have := mul_le_mul_of_nonneg_left h64 hc'0.le
      have := mul_le_mul_of_nonneg_right this hd0
      linarith
    linarith
  have hNpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast (by omega : 0 < Fintype.card V)
  obtain ⟨m, hF1, hF3⟩ := MHx_MAIN.stepA (Fintype.card V) d L δ' c' hNpos
    (by exact_mod_cast hdn) hd0 hc'0 hδ'0 hδ'2 (MHx_MAIN.log_ge _ hn2) hK
  obtain ⟨s, mR, mQ, h, T, hsize, hT, h16, hm, hmR, hmQ, hfm, hfR, hfQ, hD, hDU, hDQ, hDC, hh,
    h1h, hk, h134, h4mR, hcr, h11, hTn, h2n, hfrac, hlog⟩ :=
    MHx_MAIN.stepB (Fintype.card V) d m c' δ' hn2 hdn hc'0 hc'1 hδ'0 hδ'2 hF1 hF3
  obtain ⟨Lay, hLay⟩ := good_layout_exists G (Fintype.card V) d lam δ' hG hδ'0 hδ'2 hlam'
    s mR mQ m h T hsize hT h16 hm hmR hmQ hfm hfR hfQ hD hDU hDQ hDC hh
  have hcr' : (3 * ((m : ℝ) / Fintype.card V * d) + 2 * ((s : ℝ) / Fintype.card V * d)) *
      Real.log (Fintype.card V) ≤ c * δ' ^ 2 * ((mR : ℝ) / Fintype.card V * d) := by
    refine le_trans hcr ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right hc'c (by positivity)
  exact hasm V G d δ' Lay s mR mQ m h T hreg hδ'0 hδ'2 hLay hm h1h hT hmR hk h134 h4mR hcr' h11
    hTn h2n hfrac hlog
