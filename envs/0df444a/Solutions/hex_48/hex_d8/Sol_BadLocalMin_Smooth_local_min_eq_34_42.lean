-- Prove2me | solution 1 for BadLocalMin.Smooth.local_min_eq_34_42
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:58:14.239016+00:00
-- url     : https://prove2.me/submissions/33a31a0f-10d5-413e-94d3-703236fb5049

import Mathlib
import Definitions.hex_dc.hex_1d.Def_BadLocalMin_Smooth_Model

open BadLocalMin.Smooth

theorem rowLemma_E383 {N : ℕ} (s : ℝ) (dY u : Fin N → ℝ) (h0 : ∑ n, dY n = 0)
    (hu : 0 ≤ ∑ n, dY n * u n) : ∑ n, dY n ^ 2 ≤ ∑ n, (s - dY n - u n) ^ 2 := by
  have h : ∀ n, (s - dY n - u n) ^ 2 = ((s - u n) ^ 2 + dY n ^ 2) + (2 * (dY n * u n) - 2 * s * dY n) := by
    intro n; ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ n, 2 * s * dY n = 0 := by rw [← Finset.mul_sum, h0]; simp
  have h2 : 0 ≤ ∑ n, (s - u n) ^ 2 := Finset.sum_nonneg (fun n _ => sq_nonneg _)
  have h3 : ∑ n, 2 * (dY n * u n) = 2 * ∑ n, dY n * u n := by rw [Finset.mul_sum]
  rw [h1, h3]; linarith

theorem postConst_E383 (σ : ℝ → ℝ) (a : ℝ) {d : ℕ → ℕ} {H N : ℕ} (X : Fin (d 0) → Fin N → ℝ)
    (θ : Params d H) (h19ad : Constr19ad σ a θ) :
    ∀ (k : ℕ) (hk : k ≤ H), 1 ≤ k → ∀ j n, post σ X θ k hk j n = σ a := by
  intro k
  induction k with
  | zero => intro hk h; omega
  | succ k ih =>
    intro hk _ j n
    simp only [post]
    congr 1
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · have h1 := h19ad.1
      have h2 := h19ad.2.1 (by omega) j
      simp only [h1, zero_mul, Finset.sum_const_zero, zero_add]
      exact h2
    · have h3 := (h19ad.2.2 k (by omega) hpos j).2
      have : ∀ j', post σ X θ k (by omega) j' n = σ a := fun j' => ih (by omega) hpos j' n
      simp only [this]
      rw [h3, ← Finset.sum_mul]; ring

theorem tildeConst_E383 (σ : ℝ → ℝ) (a : ℝ) {d : ℕ → ℕ} {H N : ℕ} (X : Fin (d 0) → Fin N → ℝ)
    (θ θ' : Params d H) (h19ad : Constr19ad σ a θ) :
    ∀ (k : ℕ) (hk : k ≤ H), 1 ≤ k → ∀ j n m,
      post σ X (tilde θ θ') k hk j n = post σ X (tilde θ θ') k hk j m := by
  intro k
  induction k with
  | zero => intro hk h; omega
  | succ k ih =>
    intro hk _ j n m
    simp only [post]
    congr 1
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · have h1 : ∀ (i : Fin (d 1)) (j' : Fin (d 0)), (tilde θ θ').1 ⟨0, Nat.succ_pos H⟩ i j' = 0 := by
        intro i j'
        have := h19ad.1 i j'
        simpa [tilde] using this
      simp only [h1, zero_mul, Finset.sum_const_zero]
    · congr 1
      refine Finset.sum_congr rfl (fun j' _ => ?_)
      rw [ih (by omega) hpos j' n m]

theorem solution (H N : ℕ) (d : ℕ → ℕ) (σ : ℝ → ℝ) (X : Fin (d 0) → Fin N → ℝ)
    (a : ℝ) (hH : 1 ≤ H) (hdH : 1 ≤ d H) (dY : Fin (d (H + 1)) → Fin N → ℝ)
    (hdY : ∀ i, ∑ n, dY i n = 0) (θ : Params d H)
    (h19ad : Constr19ad σ a θ) (h19e : Constr19e θ)
    (h32 : ∃ δH γH : ℝ, 0 < δH ∧ 0 < γH ∧
      ∀ θ' ∈ Metric.ball θ δH, ∀ (i : Fin (d (H + 1))) (j : Fin (d H)),
        γH * ∑ n, (post σ X θ' H le_rfl j n - post σ X (tilde θ θ') H le_rfl j n) ^ 2 ≤
          ∑ n, dY i n * (post σ X θ' H le_rfl j n - post σ X (tilde θ θ') H le_rfl j n)) :
    IsLocalMin (loss σ X (fun i n => σ a - dY i n)) θ := by
  obtain ⟨δH, γH, hδ, hγ, hb⟩ := h32
  have h19e' : ∀ i j, θ.1 (Fin.last H) i j = 1 / (d H : ℝ) := h19e
  have hdpos : (0:ℝ) < d H := by exact_mod_cast hdH
  have hloss : loss σ X (fun i n => σ a - dY i n) θ = ∑ i, ∑ n, dY i n ^ 2 := by
    unfold loss
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun n _ => ?_))
    have : output σ X θ i n = σ a := by
      unfold output
      simp only [h19e', postConst_E383 σ a X θ h19ad H le_rfl hH]
      simp
      field_simp
    rw [this]; ring
  unfold IsLocalMin IsMinFilter
  have hmem : Metric.ball θ (min δH (1 / (d H : ℝ))) ∈ nhds θ := Metric.ball_mem_nhds _ (lt_min hδ (by positivity))
  filter_upwards [hmem] with θ' hθ'
  rw [hloss]
  have hθ1 : θ' ∈ Metric.ball θ δH := Metric.ball_subset_ball (min_le_left _ _) hθ'
  have hdist : dist θ' θ < 1 / (d H : ℝ) := lt_of_lt_of_le hθ' (min_le_right _ _)
  have hw : ∀ i j, 0 < θ'.1 (Fin.last H) i j := by
    intro i j
    have h1 : dist (θ'.1 (Fin.last H) i j) (θ.1 (Fin.last H) i j) ≤ dist θ' θ := by
      calc _ ≤ dist (θ'.1 (Fin.last H) i) (θ.1 (Fin.last H) i) := dist_le_pi_dist _ _ j
        _ ≤ dist (θ'.1 (Fin.last H)) (θ.1 (Fin.last H)) := dist_le_pi_dist _ _ i
        _ ≤ dist θ'.1 θ.1 := dist_le_pi_dist _ _ _
        _ ≤ dist θ' θ := by rw [Prod.dist_eq]; exact le_max_left _ _
    rw [Real.dist_eq, h19e' i j] at h1
    have := (abs_lt.mp (lt_of_le_of_lt h1 hdist)).1
    linarith
  unfold loss
  refine Finset.sum_le_sum (fun i _ => ?_)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  set n0 : Fin N := ⟨0, hN⟩
  set T' := post σ X θ' H le_rfl with hT'
  set T := post σ X (tilde θ θ') H le_rfl with hT
  have hc : ∀ j n, T j n = T j n0 := fun j n => tildeConst_E383 σ a X θ θ' h19ad H le_rfl hH j n n0
  set w := θ'.1 (Fin.last H) i with hwdef
  have hout : ∀ n, output σ X θ' i n = ∑ j, w j * T j n0 + ∑ j, w j * (T' j n - T j n) := by
    intro n
    unfold output
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← hc j n]; ring
  have key := rowLemma_E383 (N := N) (σ a - ∑ j, w j * T j n0) (dY i)
    (fun n => ∑ j, w j * (T' j n - T j n)) (hdY i) (by
      have : ∑ n, dY i n * ∑ j, w j * (T' j n - T j n) = ∑ j, w j * ∑ n, dY i n * (T' j n - T j n) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun n _ => ?_))
        ring
      rw [this]
      refine Finset.sum_nonneg (fun j _ => mul_nonneg (hw i j).le ?_)
      have h1 := hb θ' hθ1 i j
      have h2 : 0 ≤ γH * ∑ n, (T' j n - T j n) ^ 2 :=
        mul_nonneg hγ.le (Finset.sum_nonneg (fun n _ => sq_nonneg _))
      linarith)
  calc ∑ n, dY i n ^ 2 ≤ _ := key
    _ = _ := by
      refine Finset.sum_congr rfl (fun n _ => ?_)
      rw [hout n]; ring
