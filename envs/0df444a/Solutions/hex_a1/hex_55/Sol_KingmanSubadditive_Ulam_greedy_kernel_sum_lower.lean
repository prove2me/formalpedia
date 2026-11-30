-- Prove2me | solution 1 for KingmanSubadditive.Ulam.greedy_kernel_sum_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:31:45.766184+00:00
-- url     : https://prove2.me/submissions/2d74dc65-de53-4579-8d73-7b9b8690db1f

import Mathlib
import Definitions.hex_33.hex_e8.Def_KingmanSubadditive_Ulam_Permutations
import Definitions.hex_b4.hex_bf.Def_KingmanSubadditive_Ulam_GreedyField
import Theorems.hex_63.hex_fd.Thm_KingmanSubadditive_Ulam_kernelOp_iterate_box_ge
import Theorems.hex_73.hex_90.Thm_KingmanSubadditive_Ulam_greedy_kernel_moments

open KingmanSubadditive.Ulam

lemma GKS_frac (s a b μ V θ L : ℝ) (k K : ℕ) (hs0 : 0 < s) (hkK : k ≤ K)
    (ha : a ≤ μ) (hb : b ≤ V) (hμ : 0 ≤ μ) (hV : 0 ≤ V) (hθ0 : 0 < θ) (hL : 0 < L)
    (hK : (K : ℝ) * μ ≤ (1 - θ) * s * L) :
    (k : ℝ) * a < s * L ∧
    (k : ℝ) * (b / s) / (L - k * a / s) ^ 2 ≤ K * V / (s * θ ^ 2 * L ^ 2) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkK' : (k : ℝ) ≤ K := by exact_mod_cast hkK
  have hka : (k : ℝ) * a ≤ K * μ :=
    le_trans (mul_le_mul_of_nonneg_left ha hk0) (mul_le_mul_of_nonneg_right hkK' hμ)
  have hθL : 0 < θ * s * L := by positivity
  refine ⟨by nlinarith, ?_⟩
  have hD : θ * L ≤ L - k * a / s := by
    have : (k : ℝ) * a / s ≤ (1 - θ) * L := by
      rw [div_le_iff₀ hs0]; nlinarith
    linarith
  have hnum : (k : ℝ) * (b / s) ≤ K * V / s := by
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ hs0.le
    exact le_trans (mul_le_mul_of_nonneg_left hb hk0) (mul_le_mul_of_nonneg_right hkK' hV)
  have hθL' : 0 < θ * L := by positivity
  have hsq : (θ * L) ^ 2 ≤ (L - k * a / s) ^ 2 := by
    apply pow_le_pow_left₀ hθL'.le hD
  calc (k : ℝ) * (b / s) / (L - k * a / s) ^ 2 ≤ (K * V / s) / (L - k * a / s) ^ 2 :=
        div_le_div_of_nonneg_right hnum (sq_nonneg _)
    _ ≤ (K * V / s) / (θ * L) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
    _ = K * V / (s * θ ^ 2 * L ^ 2) := by field_simp

lemma GKS_term (s m1 m2 n1 n2 μ V θ L : ℝ) (k K : ℕ) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hkK : k ≤ K) (hm1 : m1 ≤ μ) (hn1 : n1 ≤ μ) (hm2 : m2 ≤ V) (hn2 : n2 ≤ V)
    (hμ : 0 ≤ μ) (hV : 0 ≤ V) (hθ0 : 0 < θ) (hL : 0 < L)
    (hK : (K : ℝ) * μ ≤ (1 - θ) * s * L) (hY : 0 ≤ 1 - 2 * K * V / (s * θ ^ 2 * L ^ 2)) :
    (k : ℝ) * m1 < s * L ∧ (k : ℝ) * n1 < s * L ∧
    s ^ K * (1 - 2 * K * V / (s * θ ^ 2 * L ^ 2)) ≤
      s ^ k * (1 - k * (m2 / s) / (L - k * m1 / s) ^ 2 - k * (n2 / s) / (L - k * n1 / s) ^ 2) := by
  obtain ⟨hx, h1⟩ := GKS_frac s m1 m2 μ V θ L k K hs0 hkK hm1 hm2 hμ hV hθ0 hL hK
  obtain ⟨hy, h2⟩ := GKS_frac s n1 n2 μ V θ L k K hs0 hkK hn1 hn2 hμ hV hθ0 hL hK
  refine ⟨hx, hy, ?_⟩
  have hsplit : 2 * (K : ℝ) * V / (s * θ ^ 2 * L ^ 2) =
      K * V / (s * θ ^ 2 * L ^ 2) + K * V / (s * θ ^ 2 * L ^ 2) := by ring
  have hbr : 1 - 2 * (K : ℝ) * V / (s * θ ^ 2 * L ^ 2) ≤
      1 - k * (m2 / s) / (L - k * m1 / s) ^ 2 - k * (n2 / s) / (L - k * n1 / s) ^ 2 := by
    rw [hsplit]; linarith
  have hpow : s ^ K ≤ s ^ k := pow_le_pow_of_le_one hs0.le hs1 hkK
  calc s ^ K * (1 - 2 * K * V / (s * θ ^ 2 * L ^ 2))
      ≤ s ^ k * (1 - 2 * K * V / (s * θ ^ 2 * L ^ 2)) := mul_le_mul_of_nonneg_right hpow hY
    _ ≤ _ := mul_le_mul_of_nonneg_left hbr (pow_nonneg hs0.le _)

lemma GKS_core (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (B L K0 : ℕ) (μ V θ s : ℝ)
    (hs : ∑ d ∈ stepSet B, stepKernel p d = s) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hm1 : ∑ d ∈ stepSet B, stepKernel p d * (d.1 : ℝ) ≤ μ)
    (hn1 : ∑ d ∈ stepSet B, stepKernel p d * (d.2 : ℝ) ≤ μ)
    (hm2 : ∑ d ∈ stepSet B, stepKernel p d * (d.1 : ℝ) ^ 2 ≤ V)
    (hn2 : ∑ d ∈ stepSet B, stepKernel p d * (d.2 : ℝ) ^ 2 ≤ V)
    (hμ : 0 ≤ μ) (hV : 0 ≤ V) (hθ0 : 0 < θ) (hL : 0 < (L : ℝ))
    (hK : (K0 : ℝ) * μ ≤ (1 - θ) * s * L)
    (hY : 0 ≤ 1 - 2 * K0 * V / (s * θ ^ 2 * (L : ℝ) ^ 2)) :
    (K0 : ℝ) * (s ^ K0 * (1 - 2 * K0 * V / (s * θ ^ 2 * (L : ℝ) ^ 2))) ≤
      ∑ k ∈ Finset.Icc 1 K0,
        (kernelOp (stepSet B) (stepKernel p))^[k] (boxIndicator L) (0, 0) := by
  have hρ : ∀ d ∈ stepSet B, 0 ≤ stepKernel p d := by
    intro d _; unfold stepKernel
    exact mul_nonneg hp0.le (pow_nonneg (by linarith) _)
  have hconst : ∑ _k ∈ Finset.Icc 1 K0, s ^ K0 * (1 - 2 * K0 * V / (s * θ ^ 2 * (L : ℝ) ^ 2)) =
      (K0 : ℝ) * (s ^ K0 * (1 - 2 * K0 * V / (s * θ ^ 2 * (L : ℝ) ^ 2))) := by
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
  rw [← hconst]
  apply Finset.sum_le_sum
  intro k hk
  have hkK : k ≤ K0 := (Finset.mem_Icc.1 hk).2
  obtain ⟨hx, hy, h⟩ := GKS_term s _ _ _ _ μ V θ L k K0 hs0 hs1 hkK hm1 hn1 hm2 hn2 hμ hV hθ0
    hL hK hY
  exact le_trans h (kernelOp_iterate_box_ge (stepSet B) (stepKernel p) hρ L k s _ _ _ _ hs rfl rfl
    rfl rfl hs0 hx hy)

lemma GKS_powbound (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ) :
    (1 - p) ^ m * (1 + m * p) ≤ 1 := by
  have h1 : 1 + (m : ℝ) * p ≤ (1 + p) ^ m := one_add_mul_le_pow (by linarith) m
  have h2 : (1 - p) ^ m * (1 + p) ^ m ≤ 1 := by
    rw [← mul_pow]; apply pow_le_one₀ (by nlinarith) (by nlinarith)
  calc (1 - p) ^ m * (1 + m * p) ≤ (1 - p) ^ m * (1 + p) ^ m :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg (by linarith) _)
    _ ≤ 1 := h2

/-- The Chebyshev error term is small. -/
lemma GKS_Y (K V s θ L μ W N q r ε : ℝ) (hK0 : 0 ≤ K) (hK : K * μ ≤ s * L) (hs : 0 < s)
    (hθ : 0 < θ) (hL : W / 2 ≤ L) (hW : 0 < W) (hμ : r * W / q ≤ μ) (hV0 : 0 ≤ V)
    (hV : V ≤ 5 * W ^ 2 / N) (hqN : q ^ 2 = N) (hq : 0 < q) (hr : 0 < r) (hε : 0 < ε)
    (hqb : 20 / (r * θ ^ 2 * ε) ≤ q) :
    2 * K * V / (s * θ ^ 2 * L ^ 2) ≤ ε := by
  have hL0 : 0 < L := by linarith
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  rw [div_le_iff₀ (by positivity)]
  -- 2 V ≤ ε θ² L μ
  have hq2 : 20 ≤ r * θ ^ 2 * ε * q := by
    rw [div_le_iff₀ (by positivity)] at hqb; linarith
  have hLμ : W / 2 * (r * W / q) ≤ L * μ := mul_le_mul hL hμ (by positivity) hL0.le
  have hV' : V ≤ 5 * W ^ 2 / q ^ 2 := by rw [hqN]; exact hV
  have key : 2 * V ≤ ε * θ ^ 2 * (L * μ) := by
    have e1 : 2 * V ≤ 10 * W ^ 2 / q ^ 2 := by
      have : 10 * W ^ 2 / q ^ 2 = 2 * (5 * W ^ 2 / q ^ 2) := by ring
      linarith
    have e2 : 10 * W ^ 2 / q ^ 2 ≤ ε * θ ^ 2 * (W / 2 * (r * W / q)) := by
      have : ε * θ ^ 2 * (W / 2 * (r * W / q)) = (r * θ ^ 2 * ε * q) * (W ^ 2 / (2 * q ^ 2)) := by
        field_simp
      rw [this]
      have : 10 * W ^ 2 / q ^ 2 = 20 * (W ^ 2 / (2 * q ^ 2)) := by field_simp; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hq2 (by positivity)
    have e3 : ε * θ ^ 2 * (W / 2 * (r * W / q)) ≤ ε * θ ^ 2 * (L * μ) :=
      mul_le_mul_of_nonneg_left hLμ (by positivity)
    linarith
  -- multiply
  have : 2 * K * V * μ ≤ ε * (s * θ ^ 2 * L ^ 2) * μ := by
    calc 2 * K * V * μ = (K * μ) * (2 * V) := by ring
      _ ≤ (s * L) * (ε * θ ^ 2 * (L * μ)) := mul_le_mul hK key (by positivity) (by positivity)
      _ = ε * (s * θ ^ 2 * L ^ 2) * μ := by ring
  exact le_of_mul_le_mul_right this hμ0

/-- Final arithmetic. -/
lemma GKS_final (η η1 θ ε S q K0 sK Y A : ℝ) (hη1 : η1 ≤ η) (hη10 : 0 < η1) (hη11 : η1 ≤ 1)
    (hθ : θ = η1 / 3) (hε : ε = η1 / 10) (hS : 0 < S) (hq : 0 ≤ q)
    (hsK : 1 - ε ≤ sK) (hY : 1 - ε ≤ Y) (hA : A = (1 - θ) * (1 - ε) ^ 3 * (S * q) - 1)
    (hK0 : A ≤ K0) (hK00 : 0 ≤ K0) (hq6 : 6 / (η1 * S) ≤ q) :
    (1 - η) * S * q ≤ K0 * (sK * Y) := by
  have hε0 : 0 ≤ 1 - ε := by rw [hε]; linarith
  have h1 : (1 - ε) * (1 - ε) ≤ sK * Y := mul_le_mul hsK hY hε0 (le_trans hε0 hsK)
  have h2 : A * ((1 - ε) * (1 - ε)) ≤ K0 * (sK * Y) := by
    calc A * ((1 - ε) * (1 - ε)) ≤ K0 * ((1 - ε) * (1 - ε)) :=
          mul_le_mul_of_nonneg_right hK0 (by positivity)
      _ ≤ K0 * (sK * Y) := mul_le_mul_of_nonneg_left h1 hK00
  have hbern : 1 - 5 * ε ≤ (1 - ε) ^ 5 := by
    have := one_add_mul_le_pow (a := -ε) (by rw [hε]; linarith) 5
    push_cast at this; linarith
  have hSq : 0 ≤ S * q := by positivity
  have h6 : 1 ≤ η1 / 6 * (S * q) := by
    rw [div_le_iff₀ (by positivity)] at hq6; nlinarith
  have h3 : (1 - 5 * η1 / 6) * (S * q) ≤ (1 - θ) * (1 - ε) ^ 5 * (S * q) := by
    apply mul_le_mul_of_nonneg_right _ hSq
    have hθ1 : 0 ≤ 1 - θ := by rw [hθ]; linarith
    calc 1 - 5 * η1 / 6 ≤ (1 - θ) * (1 - 5 * ε) := by rw [hθ, hε]; nlinarith
      _ ≤ (1 - θ) * (1 - ε) ^ 5 := mul_le_mul_of_nonneg_left hbern hθ1
  have h4 : A * ((1 - ε) * (1 - ε)) = (1 - θ) * (1 - ε) ^ 5 * (S * q) - (1 - ε) * (1 - ε) := by
    rw [hA]; ring
  have h5 : (1 - ε) * (1 - ε) ≤ 1 := by rw [hε]; nlinarith
  have h7 : (1 - η) * S * q ≤ (1 - η1) * (S * q) := by
    have : (1 - η) * S * q = (1 - η) * (S * q) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) hSq
  nlinarith

set_option maxHeartbeats 4000000 in
theorem solution (η : ℝ) (hη : 0 < η) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∃ W0 : ℕ, ∀ W : ℕ, W0 ≤ W →
      ∃ B L K0 : ℕ, L + B ≤ W ∧
        (1 - η) * Real.sqrt (8 / Real.pi) * Real.sqrt N ≤
          ∑ k ∈ Finset.Icc 1 K0,
            (kernelOp (stepSet B) (stepKernel ((N : ℝ) / (W : ℝ) ^ 2)))^[k] (boxIndicator L) (0, 0) := by
  obtain ⟨η1, hη1def⟩ : ∃ x, x = min η 1 := ⟨_, rfl⟩
  have hη10 : 0 < η1 := by rw [hη1def]; exact lt_min hη one_pos
  have hη11 : η1 ≤ 1 := by rw [hη1def]; exact min_le_right _ _
  have hη1η : η1 ≤ η := by rw [hη1def]; exact min_le_left _ _
  obtain ⟨ε, hεdef⟩ : ∃ x, x = η1 / 10 := ⟨_, rfl⟩
  obtain ⟨θ, hθdef⟩ : ∃ x, x = η1 / 3 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hεdef]; positivity
  have hε1 : ε < 1 := by rw [hεdef]; linarith
  have hθ0 : 0 < θ := by rw [hθdef]; positivity
  obtain ⟨r, hrdef⟩ : ∃ x, x = Real.sqrt (Real.pi / 8) := ⟨_, rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ x, x = Real.sqrt (8 / Real.pi) := ⟨_, rfl⟩
  have hr : 0 < r := by rw [hrdef]; apply Real.sqrt_pos.2; positivity
  have hS : 0 < S := by rw [hSdef]; apply Real.sqrt_pos.2; positivity
  have hrS : r * S = 1 := by
    rw [hrdef, hSdef, ← Real.sqrt_mul (by positivity)]
    rw [show Real.pi / 8 * (8 / Real.pi) = 1 by field_simp]; simp
  obtain ⟨M, hMdef⟩ : ∃ x : ℕ, x = ⌈10 / η1⌉₊ + 2 := ⟨_, rfl⟩
  have hM2 : (2 : ℝ) ≤ M := by rw [hMdef]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈10 / η1⌉₊]
  have hM0 : (0 : ℝ) < M := by linarith
  have hMε : 1 / (M : ℝ) ≤ ε := by
    have h1 : 10 / η1 ≤ (M : ℝ) := by
      rw [hMdef]; push_cast; linarith [Nat.le_ceil (10 / η1)]
    rw [div_le_iff₀ hM0, hεdef]
    rw [div_le_iff₀ hη10] at h1; linarith
  -- N0
  refine ⟨⌈1 + 16 * (M : ℝ) ^ 2 / ε + (16 * (M : ℝ) ^ 2 / (r * ε)) ^ 2 +
      (20 / (r * θ ^ 2 * ε)) ^ 2 + (6 / (η1 * S)) ^ 2⌉₊, ?_⟩
  intro N hN
  have hNr : 1 + 16 * (M : ℝ) ^ 2 / ε + (16 * (M : ℝ) ^ 2 / (r * ε)) ^ 2 +
      (20 / (r * θ ^ 2 * ε)) ^ 2 + (6 / (η1 * S)) ^ 2 ≤ N := Nat.ceil_le.1 hN
  have t1 : 0 ≤ 16 * (M : ℝ) ^ 2 / ε := by positivity
  have t2 := sq_nonneg (16 * (M : ℝ) ^ 2 / (r * ε))
  have t3 := sq_nonneg (20 / (r * θ ^ 2 * ε))
  have t4 := sq_nonneg (6 / (η1 * S))
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hNM : 16 * (M : ℝ) ^ 2 / ε ≤ N := by linarith
  obtain ⟨q, hqdef⟩ : ∃ x, x = Real.sqrt N := ⟨_, rfl⟩
  have hqN : q ^ 2 = N := by rw [hqdef]; exact Real.sq_sqrt (by positivity)
  have hq0 : 0 < q := by rw [hqdef]; apply Real.sqrt_pos.2; linarith
  have hsq : ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ N → x ≤ q := by
    intro x hx h; rw [hqdef]; exact le_trans (le_abs_self x) (Real.abs_le_sqrt h)
  have hqa : 16 * (M : ℝ) ^ 2 / (r * ε) ≤ q := hsq _ (by positivity) (by linarith)
  have hqb : 20 / (r * θ ^ 2 * ε) ≤ q := hsq _ (by positivity) (by linarith)
  have hqc : 6 / (η1 * S) ≤ q := hsq _ (by positivity) (by linarith)
  -- W0
  refine ⟨⌈4 * (M : ℝ) + 8 * N + 7 * q / (ε * r) + 1⌉₊, ?_⟩
  intro W hW
  have hWr : 4 * (M : ℝ) + 8 * N + 7 * q / (ε * r) + 1 ≤ W := Nat.ceil_le.1 hW
  have t5 : 0 ≤ 7 * q / (ε * r) := by positivity
  have hW0 : (0 : ℝ) < W := by linarith
  have hW4M : 4 * (M : ℝ) ≤ W := by linarith
  have hW8N : 8 * (N : ℝ) ≤ W := by linarith
  have hWq : 7 * q / (ε * r) ≤ W := by linarith
  have hW2 : 8 * (N : ℝ) ≤ (W : ℝ) ^ 2 := by nlinarith only [hW8N, hN1]
  -- B, L
  refine ⟨W / M, W - W / M, ⌊(1 - θ) * (1 - (1 - (N : ℝ) / (W : ℝ) ^ 2) ^ (W / M * (W / M - 1) / 2))
      * ((W - W / M : ℕ) : ℝ) / (7 + r * W / q)⌋₊, by have := Nat.div_le_self W M; omega, ?_⟩
  obtain ⟨B, hBdef⟩ : ∃ x : ℕ, x = W / M := ⟨_, rfl⟩
  rw [← hBdef]
  have hBW : B ≤ W := by rw [hBdef]; exact Nat.div_le_self W M
  have hBM : (B : ℝ) * M ≤ W := by
    have : B * M ≤ W := by rw [hBdef]; exact Nat.div_mul_le_self W M
    exact_mod_cast this
  have hBM' : (W : ℝ) < (B + 1) * M := by
    have hMpos : 0 < M := by exact_mod_cast hM0
    have : W < (B + 1) * M := by
      rw [hBdef]; have h1 := Nat.div_add_mod W M; have h2 := Nat.mod_lt W hMpos; nlinarith only [h1, h2]
    exact_mod_cast this
  obtain ⟨L, hLdef⟩ : ∃ x : ℕ, x = W - B := ⟨_, rfl⟩
  rw [← hLdef]
  have hLr : (L : ℝ) = W - B := by rw [hLdef]; push_cast [hBW]; ring
  obtain ⟨p, hpdef⟩ : ∃ x : ℝ, x = (N : ℝ) / (W : ℝ) ^ 2 := ⟨_, rfl⟩
  rw [← hpdef]
  have hp0 : 0 < p := by rw [hpdef]; positivity
  have hp1 : p ≤ 1 := by rw [hpdef, div_le_one (by positivity)]; linarith
  obtain ⟨hs, hm1, hn1, hm2, hn2⟩ := greedy_kernel_moments p hp0 hp1 B
  obtain ⟨m, hmdef⟩ : ∃ x : ℕ, x = B * (B - 1) / 2 := ⟨_, rfl⟩
  rw [← hmdef] at hs ⊢
  obtain ⟨s, hsdef⟩ : ∃ x : ℝ, x = 1 - (1 - p) ^ m := ⟨_, rfl⟩
  rw [← hsdef] at hs ⊢
  have hsqrt : Real.sqrt (Real.pi / (8 * p)) = r * W / q := by
    have : Real.pi / (8 * p) = Real.pi / 8 * (W / q) ^ 2 := by
      rw [hpdef, div_pow, hqN]; field_simp
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), hrdef]; ring
  rw [hsqrt] at hm1 hn1
  obtain ⟨μ, hμdef⟩ : ∃ x : ℝ, x = 7 + r * W / q := ⟨_, rfl⟩
  rw [← hμdef]
  have hm1' : ∑ d ∈ stepSet B, stepKernel p d * (d.1 : ℝ) ≤ μ := by rw [hμdef]; linarith
  rw [← hμdef] at hn1
  have hμW : r * W / q ≤ μ := by rw [hμdef]; linarith
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hμW
  -- m lower bound
  have hBr : (W : ℝ) / M - 1 ≤ B := by
    rw [div_sub_one hM0.ne', div_le_iff₀ hM0]
    have e : ((B : ℝ) + 1) * M = B * M + M := by ring
    linarith only [e, hBM']
  have hB1 : (W : ℝ) / (2 * M) ≤ B - 1 := by
    have h4 : 2 ≤ (W : ℝ) / (2 * M) := by rw [le_div_iff₀ (by positivity)]; linarith
    have : (W : ℝ) / M = 2 * ((W : ℝ) / (2 * M)) := by field_simp
    linarith
  have hB1n : 1 ≤ B := by
    have : (1 : ℝ) ≤ B := by
      have : 0 ≤ (W : ℝ) / (2 * M) := by positivity
      linarith
    exact_mod_cast this
  have hm : (W : ℝ) ^ 2 / (16 * M ^ 2) ≤ m := by
    have h2m : B * (B - 1) ≤ 2 * m + 1 := by
      rw [hmdef]; have := Nat.div_add_mod (B * (B - 1)) 2; have := Nat.mod_lt (B * (B - 1)) two_pos
      omega
    have h2m' : (B : ℝ) * ((B : ℝ) - 1) ≤ 2 * m + 1 := by
      have : ((B * (B - 1) : ℕ) : ℝ) = (B : ℝ) * ((B : ℝ) - 1) := by push_cast [hB1n]; ring
      rw [← this]; exact_mod_cast h2m
    have hsq1 : ((W : ℝ) / (2 * M)) ^ 2 ≤ ((B : ℝ) - 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hB1 2
    have hsq2 : ((B : ℝ) - 1) ^ 2 ≤ (B : ℝ) * ((B : ℝ) - 1) := by nlinarith only [(show (1:ℝ) ≤ B by exact_mod_cast hB1n)]
    have hW16 : 1 ≤ (W : ℝ) ^ 2 / (8 * M ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith only [hW4M, hM0]
    have e1 : ((W : ℝ) / (2 * M)) ^ 2 = 2 * ((W : ℝ) ^ 2 / (8 * M ^ 2)) := by field_simp; ring
    have e2 : (W : ℝ) ^ 2 / (16 * M ^ 2) = ((W : ℝ) ^ 2 / (8 * M ^ 2)) / 2 := by field_simp; ring
    rw [e2]; linarith
  -- 1 - s ≤ 16 M² / N
  have hmp : (N : ℝ) / (16 * M ^ 2) ≤ m * p := by
    calc (N : ℝ) / (16 * M ^ 2) = (W : ℝ) ^ 2 / (16 * M ^ 2) * p := by rw [hpdef]; field_simp
      _ ≤ m * p := mul_le_mul_of_nonneg_right hm hp0.le
  have hmp0 : 0 < (m : ℝ) * p := lt_of_lt_of_le (by positivity) hmp
  have h1s : 1 - s ≤ 16 * M ^ 2 / N := by
    have hpb := GKS_powbound p hp0.le hp1 m
    have : 1 - s = (1 - p) ^ m := by rw [hsdef]; ring
    rw [this]
    have hpm0 : 0 ≤ (1 - p) ^ m := pow_nonneg (by linarith) _
    have hA : (1 - p) ^ m ≤ 1 / (m * p) := by
      rw [le_div_iff₀ hmp0]; nlinarith only [hpb, hpm0]
    calc (1 - p) ^ m ≤ 1 / (m * p) := hA
      _ ≤ 1 / ((N : ℝ) / (16 * M ^ 2)) := one_div_le_one_div_of_le (by positivity) hmp
      _ = 16 * M ^ 2 / N := by field_simp
  have h1sε : 1 - s ≤ ε := by
    have : 16 * (M : ℝ) ^ 2 / N ≤ ε := by
      rw [div_le_iff₀ (by positivity)]; rw [div_le_iff₀ hε0] at hNM; linarith
    linarith
  have hs1 : s ≤ 1 := by rw [hsdef]; have := pow_nonneg (by linarith : (0 : ℝ) ≤ 1 - p) m; linarith
  have hs0 : 0 < s := by linarith
  -- L bounds
  have hL1 : (1 - ε) * W ≤ L := by
    rw [hLr]
    have : (B : ℝ) ≤ W * (1 / M) := by rw [mul_one_div, le_div_iff₀ hM0]; exact hBM
    nlinarith only [this, hMε, hW0]
  have hL2 : (W : ℝ) / 2 ≤ L := by
    rw [hLr]
    have : (B : ℝ) ≤ W / 2 := by
      rw [le_div_iff₀ two_pos]; nlinarith only [hBM, hM2, (Nat.cast_nonneg B : (0:ℝ) ≤ B)]
    linarith
  have hL0 : (0 : ℝ) < L := by linarith
  -- V
  obtain ⟨V, hVdef⟩ : ∃ x : ℝ, x = 4 / p + 8 := ⟨_, rfl⟩
  rw [← hVdef] at hm2 hn2
  have hV0 : 0 ≤ V := by rw [hVdef]; positivity
  have hV5 : V ≤ 5 * W ^ 2 / N := by
    rw [hVdef, hpdef]
    have hN0 : (0 : ℝ) < N := by linarith
    have : 4 / ((N : ℝ) / W ^ 2) = 4 * W ^ 2 / N := by field_simp
    rw [this]
    have : (8 : ℝ) ≤ W ^ 2 / N := by rw [le_div_iff₀ hN0]; linarith
    have : 5 * (W : ℝ) ^ 2 / N = 4 * W ^ 2 / N + W ^ 2 / N := by ring
    linarith
  -- K0
  obtain ⟨K0, hK0def⟩ : ∃ x : ℕ, x = ⌊(1 - θ) * s * (L : ℝ) / μ⌋₊ := ⟨_, rfl⟩
  rw [← hK0def]
  have hθ1 : 0 ≤ 1 - θ := by rw [hθdef]; linarith
  have harg0 : 0 ≤ (1 - θ) * s * (L : ℝ) / μ := by positivity
  have hK0le : (K0 : ℝ) ≤ (1 - θ) * s * L / μ := by rw [hK0def]; exact Nat.floor_le harg0
  have hK0ge : (1 - θ) * s * L / μ - 1 ≤ K0 := by
    rw [hK0def]; exact (Nat.sub_one_lt_floor _).le
  have hK : (K0 : ℝ) * μ ≤ (1 - θ) * s * L := by
    rw [le_div_iff₀ hμ0] at hK0le; exact hK0le
  have hKsL : (K0 : ℝ) * μ ≤ s * L := by
    have : (1 - θ) * s * L ≤ s * L := by
      have : 0 ≤ θ * (s * L) := by positivity
      nlinarith only [this]
    linarith
  -- Y
  have hYb := GKS_Y K0 V s θ L μ W N q r ε (Nat.cast_nonneg _) hKsL hs0 hθ0 hL2 hW0 hμW hV0 hV5
    hqN hq0 hr hε0 hqb
  have hY : 0 ≤ 1 - 2 * K0 * V / (s * θ ^ 2 * (L : ℝ) ^ 2) := by linarith
  have hcore := GKS_core p hp0 hp1 B L K0 μ V θ s hs hs0 hs1 hm1' hn1 hm2 hn2 hμ0.le hV0 hθ0 hL0 hK hY
  refine le_trans ?_ hcore
  -- K0 ≤ q / r
  have hK0q : (K0 : ℝ) ≤ q / r := by
    have h1 : (K0 : ℝ) ≤ L / μ := by
      rw [le_div_iff₀ hμ0]
      have : s * L ≤ L := by nlinarith only [hs1, hL0]
      linarith
    have h2 : (L : ℝ) / μ ≤ W / (r * W / q) := by
      apply div_le_div₀ (by positivity) (by linarith) (by positivity) hμW
    have h3 : (W : ℝ) / (r * W / q) = q / r := by field_simp
    linarith
  -- s^K0
  have hsK : 1 - ε ≤ s ^ K0 := by
    have hb := one_add_mul_le_pow (a := -(1 - s)) (by linarith) K0
    have e : 1 + -(1 - s) = s := by ring
    rw [e] at hb
    have hprod : (K0 : ℝ) * (1 - s) ≤ q / r * (16 * M ^ 2 / N) :=
      mul_le_mul hK0q h1s (by linarith) (by positivity)
    have hval : q / r * (16 * (M : ℝ) ^ 2 / N) = 16 * M ^ 2 / (r * q) := by
      rw [← hqN]; field_simp
    have hsmall : 16 * (M : ℝ) ^ 2 / (r * q) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hqa; linarith
    linarith
  -- L/μ
  have hWμ : (1 - ε) * (S * q) ≤ W / μ := by
    rw [le_div_iff₀ hμ0, hμdef]
    have hSr : S = 1 / r := by field_simp; linarith
    rw [hSr]
    have h7 : 7 * q ≤ ε * r * W := by
      rw [div_le_iff₀ (by positivity)] at hWq; linarith
    have : (1 - ε) * (1 / r * q) * (7 + r * W / q) = (1 - ε) * (7 * q / r + W) := by
      field_simp
    rw [this]
    have : 7 * q / r ≤ ε * W := by rw [div_le_iff₀ hr]; linarith
    have h0 : 0 ≤ 7 * q / r := by positivity
    nlinarith only [this, hε0, hε1, hW0, h0, mul_nonneg hε0.le h0]
  have hLμ : (1 - ε) * ((1 - ε) * (S * q)) ≤ L / μ := by
    calc (1 - ε) * ((1 - ε) * (S * q)) ≤ (1 - ε) * (W / μ) :=
          mul_le_mul_of_nonneg_left hWμ (by linarith)
      _ = (1 - ε) * W / μ := by ring
      _ ≤ L / μ := div_le_div_of_nonneg_right hL1 hμ0.le
  have hA : (1 - θ) * (1 - ε) ^ 3 * (S * q) - 1 ≤ K0 := by
    have : (1 - θ) * (1 - ε) ^ 3 * (S * q) ≤ (1 - θ) * s * L / μ := by
      have e : (1 - θ) * s * L / μ = (1 - θ) * (s * (L / μ)) := by ring
      rw [e, show (1 - θ) * (1 - ε) ^ 3 * (S * q) = (1 - θ) * ((1 - ε) ^ 3 * (S * q)) by ring]
      apply mul_le_mul_of_nonneg_left _ hθ1
      have : (1 - ε) ^ 3 * (S * q) = (1 - ε) * ((1 - ε) * ((1 - ε) * (S * q))) := by ring
      rw [this]
      have hε' : 0 ≤ 1 - ε := by linarith
      exact mul_le_mul (by linarith) hLμ (by positivity) hs0.le
    linarith
  have hfin := GKS_final η η1 θ ε S q K0 (s ^ K0) (1 - 2 * K0 * V / (s * θ ^ 2 * (L : ℝ) ^ 2))
    ((1 - θ) * (1 - ε) ^ 3 * (S * q) - 1) hη1η hη10 hη11 hθdef hεdef hS hq0.le hsK (by linarith) rfl
    hA (Nat.cast_nonneg _) hqc
  rw [← hSdef, ← hqdef]
  exact hfin
