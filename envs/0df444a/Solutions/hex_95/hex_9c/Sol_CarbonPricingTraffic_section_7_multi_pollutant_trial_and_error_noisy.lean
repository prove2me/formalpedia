-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_noisy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:23:22.832718+00:00
-- url     : https://prove2.me/submissions/d9d6b73f-9c9d-428a-834d-6b8202fb5bbf

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_10.hex_3b.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error

namespace MNoisy

theorem sqrt_sum_add_le {J : Type} [Fintype J] (f h : J → ℝ) :
    Real.sqrt (∑ j, (f j + h j) ^ 2) ≤ Real.sqrt (∑ j, f j ^ 2) + Real.sqrt (∑ j, h j ^ 2) := by
  have hF : 0 ≤ ∑ j, f j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hH : 0 ≤ ∑ j, h j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs : (∑ j, f j * h j) ^ 2 ≤ (∑ j, f j ^ 2) * (∑ j, h j ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hfh : ∑ j, f j * h j ≤ Real.sqrt (∑ j, f j ^ 2) * Real.sqrt (∑ j, h j ^ 2) := by
    rw [← Real.sqrt_mul hF]
    exact Real.le_sqrt_of_sq_le hcs
  have hexp : ∑ j, (f j + h j) ^ 2 = ∑ j, f j ^ 2 + 2 * ∑ j, f j * h j + ∑ j, h j ^ 2 := by
    simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Real.sqrt_le_left (by positivity)]
  rw [hexp]
  have h1 := Real.sq_sqrt hF
  have h2 := Real.sq_sqrt hH
  nlinarith

end MNoisy

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (α : ℝ) (hα : 0 < α)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = max 0 (lam k j + α * (obs k j - B j)))
    (hnoise : Summable fun k =>
      Real.sqrt (∑ j, (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2)) :
    (α * ∑ j, ∑ ip, g j ip ^ 2 ≤ 2 * μ → ∀ n,
      Real.sqrt (∑ j, (lam n j - ls j) ^ 2) ≤ Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2) +
        α * ∑ k ∈ Finset.range n,
          Real.sqrt (∑ j, (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2)) ∧
    (α * ∑ j, ∑ ip, g j ip ^ 2 < 2 * μ →
      Filter.Tendsto (fun k => ∑ ip, (xs (lam k) ip - xstar ip) ^ 2) Filter.atTop (nhds 0)) := by
  set C := ∑ j, ∑ ip, g j ip ^ 2 with hC
  set Gt : J → N.Flow → ℝ := fun j x => Inst.totalExt (Inst.constExt g) j x with hGt
  set ν : ℕ → ℝ := fun k => Real.sqrt (∑ j, (obs k j - Gt j (xs (lam k))) ^ 2) with hν
  set D : ℕ → ℝ := fun k => ∑ j, (lam k j - ls j) ^ 2 with hD
  set E : ℕ → ℝ := fun k => ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 with hE
  set c := α * (2 * μ - α * C) with hcdef
  have hE0 : ∀ k, 0 ≤ E k := fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD0 : ∀ k, 0 ≤ D k := fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hν0 : ∀ k, 0 ≤ ν k := fun k => Real.sqrt_nonneg _
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => rw [hstep k j]; exact le_max_left _ _
  -- the noiseless next price and its Fejér bound
  set nx : ℕ → J → ℝ := fun k j => max 0 (lam k j + α * (Gt j (xs (lam k)) - B j)) with hnx
  set A : ℕ → ℝ := fun k => ∑ j, (nx k j - ls j) ^ 2 with hA
  have hA0 : ∀ k, 0 ≤ A k := fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have fej : ∀ k, A k ≤ D k - c * E k := by
    intro k
    let lam' : ℕ → J → ℝ := fun n => Nat.rec (lam k)
      (fun _ l j => max 0 (l j + α * (Inst.totalExt (Inst.constExt g) j (xs l) - B j))) n
    have h1 := (section_7_multi_pollutant_trial_and_error N τ μ hμ hsm g B α hα xs hxs
      ls hls xstar hxstar hB hcs lam' (fun j => hnn k j) (fun n j => rfl)).1 0
    exact h1
  -- perturbation by the noise
  have hpert : ∀ k, Real.sqrt (D (k + 1)) ≤ Real.sqrt (A k) + α * ν k := by
    intro k
    have hsplit : D (k + 1) = ∑ j, ((nx k j - ls j) + (lam (k + 1) j - nx k j)) ^ 2 := by
      simp only [hD]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit]
    refine (MNoisy.sqrt_sum_add_le _ _).trans (add_le_add_right ?_ _)
    have hterm : ∀ j, (lam (k + 1) j - nx k j) ^ 2 ≤
        (α * (obs k j - Gt j (xs (lam k)))) ^ 2 := by
      intro j
      rw [hstep k j]
      have h := abs_max_sub_max_le_abs (lam k j + α * (obs k j - B j))
        (lam k j + α * (Gt j (xs (lam k)) - B j)) 0
      rw [max_comm (lam k j + α * (obs k j - B j)) 0,
        max_comm (lam k j + α * (Gt j (xs (lam k)) - B j)) 0] at h
      have heq : lam k j + α * (obs k j - B j) - (lam k j + α * (Gt j (xs (lam k)) - B j)) =
          α * (obs k j - Gt j (xs (lam k))) := by ring
      rw [heq] at h
      calc (max 0 (lam k j + α * (obs k j - B j)) - nx k j) ^ 2
          = |max 0 (lam k j + α * (obs k j - B j)) - nx k j| ^ 2 := (sq_abs _).symm
        _ ≤ |α * (obs k j - Gt j (xs (lam k)))| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
        _ = _ := sq_abs _
    calc Real.sqrt (∑ j, (lam (k + 1) j - nx k j) ^ 2)
        ≤ Real.sqrt (∑ j, (α * (obs k j - Gt j (xs (lam k)))) ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => hterm j)
      _ = α * ν k := by
          simp only [hν, mul_pow, ← Finset.mul_sum]
          rw [Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le]
  have hbound : 0 ≤ c → ∀ n, Real.sqrt (D n) ≤ Real.sqrt (D 0) +
      α * ∑ k ∈ Finset.range n, ν k := by
    intro hc0 n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hpert n
      have h2 : Real.sqrt (A n) ≤ Real.sqrt (D n) :=
        Real.sqrt_le_sqrt (by linarith [fej n, mul_nonneg hc0 (hE0 n)])
      rw [Finset.sum_range_succ, mul_add]
      linarith
  refine ⟨fun hle => hbound (mul_nonneg hα.le (by linarith)), fun hlt => ?_⟩
  have hc : 0 < c := mul_pos hα (by linarith)
  set S := ∑' k, ν k with hS
  have hpartS : ∀ n, ∑ k ∈ Finset.range n, ν k ≤ S := fun n =>
    hnoise.sum_le_tsum _ (fun k _ => hν0 k)
  have hνS : ∀ k, ν k ≤ S := fun k => hnoise.le_tsum k (fun j _ => hν0 j)
  have hS0 : 0 ≤ S := tsum_nonneg hν0
  set R := Real.sqrt (D 0) + α * S with hR
  have hRD : ∀ n, Real.sqrt (D n) ≤ R := fun n =>
    (hbound hc.le n).trans (by
      have := mul_le_mul_of_nonneg_left (hpartS n) hα.le
      linarith)
  have hstepD : ∀ k, D (k + 1) ≤ D k - c * E k + (2 * α * R + α ^ 2 * S) * ν k := by
    intro k
    have h1 := hpert k
    have hsA : Real.sqrt (A k) ≤ R :=
      (Real.sqrt_le_sqrt (by linarith [fej k, mul_nonneg hc.le (hE0 k)])).trans (hRD k)
    have hsq : D (k + 1) ≤ (Real.sqrt (A k) + α * ν k) ^ 2 := by
      have := Real.sq_sqrt (hD0 (k + 1))
      have hs0 := Real.sqrt_nonneg (D (k + 1))
      nlinarith
    have hAeq := Real.sq_sqrt (hA0 k)
    have hsA0 := Real.sqrt_nonneg (A k)
    have e1 : 2 * (Real.sqrt (A k)) * (α * ν k) ≤ 2 * R * (α * ν k) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hα.le (hν0 k))
    have e2 : (α * ν k) ^ 2 ≤ α ^ 2 * S * ν k := by
      have := mul_le_mul_of_nonneg_left (hνS k) (mul_nonneg (sq_nonneg α) (hν0 k))
      nlinarith
    nlinarith [fej k]
  set W := 2 * α * R + α ^ 2 * S with hW
  have hW0 : 0 ≤ W := by
    have : 0 ≤ R := le_trans (Real.sqrt_nonneg _) (hRD 0)
    positivity
  have hpart : ∀ n, c * ∑ k ∈ Finset.range n, E k ≤ D 0 - D n + W * ∑ k ∈ Finset.range n, ν k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add]
      have := hstepD n
      linarith
  have hsum : Summable E := by
    apply summable_of_sum_range_le hE0 (c := (D 0 + W * S) / c)
    intro n
    rw [le_div_iff₀ hc]
    have h1 := hpart n
    have h2 := mul_le_mul_of_nonneg_left (hpartS n) hW0
    linarith [hD0 n]
  exact hsum.tendsto_atTop_zero
