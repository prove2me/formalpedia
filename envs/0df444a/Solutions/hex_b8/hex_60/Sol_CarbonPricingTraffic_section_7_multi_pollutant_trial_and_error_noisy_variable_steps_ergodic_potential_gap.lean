-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_noisy_variable_steps_ergodic_potential_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:52:16.380283+00:00
-- url     : https://prove2.me/submissions/0c523e30-36b9-4228-973a-1fb3b84708d7

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_5e.hex_c3.Thm_CarbonPricingTraffic_lemma_4_1_multi_value_function

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (α : ℕ → ℝ) (hα : ∀ k, 0 < α k)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = max 0 (lam k j + α k * (obs k j - B j))) :
    ∀ n : ℕ, 0 < n →
      let A := ∑ k ∈ Finset.range n, α k
      let xbar : N.Flow := fun ip => (∑ k ∈ Finset.range n, α k * xs (lam k) ip) / A
      A * (Φ xbar - Φ xstar) ≤ (∑ j, lam 0 j ^ 2) / 2 +
        (∑ k ∈ Finset.range n, α k ^ 2 * ∑ j, (obs k j - B j) ^ 2) / 2 +
        ∑ k ∈ Finset.range n, α k * ∑ j, lam k j *
          (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) := by
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => rw [hstep k j]; exact le_max_left _ _
  obtain ⟨-, hsup, -⟩ := lemma_4_1_multi_value_function N τ Φ hΦ g
  obtain ⟨G, hG⟩ : ∃ G : ℕ → J → ℝ, ∀ k j, G k j = Inst.totalExt (Inst.constExt g) j (xs (lam k)) :=
    ⟨_, fun _ _ => rfl⟩
  have hv := hsup ls hls xstar hxstar
  -- weak duality: Φ(x(λ^k)) - Φ(x*) ≤ ⟨λ^k, B - G^k⟩
  have hk : ∀ k, Φ (xs (lam k)) - Φ xstar ≤ ∑ j, lam k j * (B j - G k j) := by
    intro k
    have hvk := (hsup (lam k) (hnn k) (xs (lam k)) (hxs _ (hnn k))).1
    have h := hv.2 (lam k)
    rw [hv.1, hvk] at h
    simp only [← hG] at h
    have e1 : ∑ j, ls j * Inst.totalExt (Inst.constExt g) j xstar +
        ∑ j, (lam k j - ls j) * Inst.totalExt (Inst.constExt g) j xstar - ∑ j, lam k j * G k j =
        ∑ j, lam k j * (B j - G k j) +
          ∑ j, lam k j * (Inst.totalExt (Inst.constExt g) j xstar - B j) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have e2 : ∑ j, lam k j * (Inst.totalExt (Inst.constExt g) j xstar - B j) ≤ 0 :=
      Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hnn k j) (by linarith [hB j])
    linarith
  -- one projected step: 2α_k λ(B - G) ≤ λ² - λ'² + α_k² (G - B)²
  have hcoord : ∀ k j, 2 * α k * (lam k j * (B j - G k j)) ≤
      lam k j ^ 2 - lam (k + 1) j ^ 2 + α k ^ 2 * (obs k j - B j) ^ 2 +
        2 * α k * (lam k j * (obs k j - G k j)) := by
    intro k j
    have hsq : lam (k + 1) j ^ 2 ≤ (lam k j + α k * (obs k j - B j)) ^ 2 := by
      rw [hstep k j]
      rcases le_total 0 (lam k j + α k * (obs k j - B j)) with hu | hu
      · rw [max_eq_right hu]
      · rw [max_eq_left hu]; nlinarith [sq_nonneg (lam k j + α k * (obs k j - B j))]
    nlinarith
  -- telescoping
  have htel : ∀ n : ℕ, 2 * ∑ k ∈ Finset.range n, α k * (Φ (xs (lam k)) - Φ xstar) +
      ∑ j, lam n j ^ 2 ≤ ∑ j, lam 0 j ^ 2 +
        ∑ k ∈ Finset.range n, α k ^ 2 * ∑ j, (obs k j - B j) ^ 2 +
        2 * ∑ k ∈ Finset.range n, α k * ∑ j, lam k j * (obs k j - G k j) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := mul_le_mul_of_nonneg_left (hk n) (by linarith [hα n] : (0 : ℝ) ≤ 2 * α n)
      have h2 : 2 * α n * ∑ j, lam n j * (B j - G n j) ≤
          ∑ j, lam n j ^ 2 - ∑ j, lam (n + 1) j ^ 2 + α n ^ 2 * ∑ j, (obs n j - B j) ^ 2 +
            2 * α n * ∑ j, lam n j * (obs n j - G n j) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ => hcoord n j
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      have e3 : 2 * α n * ∑ j, lam n j * (obs n j - G n j) =
          2 * (α n * ∑ j, lam n j * (obs n j - G n j)) := by ring
      nlinarith
  intro n hn A xbar
  have hApos : 0 < A := Finset.sum_pos (fun k _ => hα k) ⟨0, Finset.mem_range.2 hn⟩
  have hfeas : ∀ k, xs (lam k) ∈ N.feasible := fun k => (hxs _ (hnn k)).1
  -- Jensen: Φ(x̄) ≤ ∑ (α_k / A) Φ(x^k)
  have hjensen : Φ xbar ≤ ∑ k ∈ Finset.range n, (α k / A) * Φ (xs (lam k)) := by
    have hx : xbar = ∑ k ∈ Finset.range n, (α k / A) • xs (lam k) := by
      funext ip
      simp only [xbar, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hx]
    have := hΦ.2.map_sum_le (t := Finset.range n) (w := fun k => α k / A)
      (p := fun k => xs (lam k)) (fun k _ => div_nonneg (hα k).le hApos.le)
      (by rw [← Finset.sum_div]; exact div_self hApos.ne')
      (fun k _ => fun ip => (hfeas k).1 ip)
    simpa only [smul_eq_mul] using this
  have hsumΦ : A * (Φ xbar - Φ xstar) ≤ ∑ k ∈ Finset.range n, α k * (Φ (xs (lam k)) - Φ xstar) := by
    have e : ∑ k ∈ Finset.range n, α k * (Φ (xs (lam k)) - Φ xstar) =
        A * (∑ k ∈ Finset.range n, (α k / A) * Φ (xs (lam k)) - Φ xstar) := by
      rw [mul_sub, Finset.mul_sum]
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl fun k _ => by field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) hApos.le
  have hT := htel n
  have hlamn : 0 ≤ ∑ j, lam n j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simp only [hG] at hT
  linarith
