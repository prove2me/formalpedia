-- Prove2me | solution 1 for BnBPEP.WeakCvx.telescoping_rate
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:24:29.582158+00:00
-- url     : https://prove2.me/submissions/ee86ac77-4340-4e33-a30c-05806cdcd028

import Mathlib
import Definitions.hex_5a.hex_be.Def_SAGA_Convex_IsProxPoint
import Definitions.hex_2e.hex_02.Def_BnBPEP_WeakCvx_IsWeakSubgrad
import Definitions.hex_a9.hex_3d.Def_BnBPEP_WeakCvx_InWeakClass

set_option autoImplicit false
open BnBPEP.WeakCvx

theorem solution {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (hL : 0 < L) (hf : InWeakClass 1 L f)
    (xstar : EuclideanSpace ℝ (Fin d)) (hxstar : ∀ z, f xstar ≤ f z)
    (R : ℝ) (hR : 0 < R) (N : ℕ) (h : ℝ)
    (x g y : ℕ → EuclideanSpace ℝ (Fin d))
    (hg : ∀ k ≤ N, IsWeakSubgrad 1 f (x k) (g k))
    (hstep : ∀ k ≤ N, x (k + 1) = x k - h • g k)
    (hy : ∀ k ≤ N + 1, SAGA.Convex.IsProxPoint f (1 / 2) (x k) (y k))
    (hinit : f (y 0) - f xstar + ‖x 0 - y 0‖ ^ 2 ≤ R ^ 2)
    (b c : ℕ → ℝ) (hb : ∀ k ≤ N + 1, 0 ≤ b k) (hc : ∀ k ≤ N, 0 ≤ c k)
    (h32 : ∀ k ≤ N,
      ‖(2 : ℝ) • (x k - y k)‖ ^ 2
          + b (k + 1) * (f (y (k + 1)) - f xstar + ‖x (k + 1) - y (k + 1)‖ ^ 2)
          - b k * (f (y k) - f xstar + ‖x k - y k‖ ^ 2)
        ≤ c k * ‖g k‖ ^ 2) :
    1 / ((N : ℝ) + 1) * ∑ i ∈ Finset.range (N + 1), ‖(2 : ℝ) • (x i - y i)‖ ^ 2
        ≤ 1 / ((N : ℝ) + 1) * (L ^ 2 * ∑ i ∈ Finset.range (N + 1), c i
            + b 0 * (f (y 0) - f xstar + ‖x 0 - y 0‖ ^ 2)
            - b (N + 1) * (f (y (N + 1)) - f xstar + ‖x (N + 1) - y (N + 1)‖ ^ 2)) ∧
      1 / ((N : ℝ) + 1) * (L ^ 2 * ∑ i ∈ Finset.range (N + 1), c i
            + b 0 * (f (y 0) - f xstar + ‖x 0 - y 0‖ ^ 2)
            - b (N + 1) * (f (y (N + 1)) - f xstar + ‖x (N + 1) - y (N + 1)‖ ^ 2))
        ≤ 1 / ((N : ℝ) + 1) * (L ^ 2 * ∑ i ∈ Finset.range (N + 1), c i + b 0 * R ^ 2) := by
  let V : ℕ → ℝ := fun k =>
    b k * (f (y k) - f xstar + ‖x k - y k‖ ^ 2)
  have hsum : ∀ k : ℕ, k ≤ N + 1 →
      (∑ i ∈ Finset.range k, ‖(2 : ℝ) • (x i - y i)‖ ^ 2) ≤
        L ^ 2 * (∑ i ∈ Finset.range k, c i) + V 0 - V k := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have hkN : k ≤ N := Nat.le_of_succ_le_succ hk
      have hkprev : k ≤ N + 1 := Nat.le_trans (Nat.le_succ k) hk
      have hprev := ih hkprev
      have hpoint := h32 k hkN
      have hgnorm : ‖g k‖ ≤ L := hf.2 (x k) (g k) (hg k hkN)
      have hgsq : ‖g k‖ ^ 2 ≤ L ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (le_of_lt hL)).2 hgnorm
      have hrhs := mul_le_mul_of_nonneg_left hgsq (hc k hkN)
      simp only [Finset.sum_range_succ]
      dsimp only [V] at hprev ⊢
      linarith only [hprev, hpoint, hrhs]
  have hfactor : 0 ≤ 1 / ((N : ℝ) + 1) := by positivity
  have hVlast : 0 ≤ V (N + 1) :=
    mul_nonneg (hb (N + 1) le_rfl)
      (add_nonneg (sub_nonneg.mpr (hxstar (y (N + 1)))) (sq_nonneg _))
  have hVfirst : V 0 ≤ b 0 * R ^ 2 :=
    mul_le_mul_of_nonneg_left hinit (hb 0 (Nat.zero_le _))
  constructor
  · exact mul_le_mul_of_nonneg_left (hsum (N + 1) le_rfl) hfactor
  · apply mul_le_mul_of_nonneg_left _ hfactor
    change L ^ 2 * (∑ i ∈ Finset.range (N + 1), c i) + V 0 - V (N + 1) ≤ _
    linarith only [hVlast, hVfirst]
