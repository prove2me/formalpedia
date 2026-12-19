-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_noisy_separate_steps_time_varying_error_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:42:13.874674+00:00
-- url     : https://prove2.me/submissions/e71238dc-2564-477f-8b16-5dec4cb5aa9e

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_22.hex_68.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_linear_rate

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
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2 / w j))
    (α : ℝ) (hα : 0 < α) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = max 0 (lam k j + α * w j * (obs k j - B j))) :
    (∀ k, Real.sqrt (∑ j, (lam (k + 1) j - ls j) ^ 2 / w j) ≤
        Real.sqrt (1 - α * κ) * Real.sqrt (∑ j, (lam k j - ls j) ^ 2 / w j) +
          α * Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2)) ∧
    ∀ n, Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) ≤
      Real.sqrt (1 - α * κ) ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) +
        α * ∑ i ∈ Finset.range n, Real.sqrt (1 - α * κ) ^ (n - 1 - i) *
          Real.sqrt (∑ j, w j * (obs i j - Inst.totalExt (Inst.constExt g) j (xs (lam i))) ^ 2) := by
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => rw [hstep k j]; exact le_max_left _ _
  set Gt : J → N.Flow → ℝ := fun j x => Inst.totalExt (Inst.constExt g) j x with hGt
  set q := Real.sqrt (1 - α * κ) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  set s : ℕ → ℝ := fun k => Real.sqrt (∑ j, (lam k j - ls j) ^ 2 / w j) with hs
  set nx : ℕ → J → ℝ := fun k j => max 0 (lam k j + α * w j * (Gt j (xs (lam k)) - B j)) with hnx
  have hws : ∀ j (a : ℝ), a ^ 2 / w j = (a / Real.sqrt (w j)) ^ 2 := fun j a => by
    rw [div_pow, Real.sq_sqrt (hw j).le]
  set e : ℕ → ℝ := fun k => Real.sqrt (∑ j, w j * (obs k j - Gt j (xs (lam k))) ^ 2) with he
  have one : ∀ k, s (k + 1) ≤ q * s k + α * e k := by
    intro k
    -- noiseless contraction
    let lam' : ℕ → J → ℝ := fun n => Nat.rec (lam k)
      (fun _ l' j => max 0 (l' j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs l') - B j))) n
    have h := section_7_multi_pollutant_trial_and_error_separate_steps_linear_rate N τ μ hμ hsm g B w hw xs hxs ls hls
      xstar hxstar hB hcs κ hκ α hα hακ hαC lam' (fun j => hnn k j) (fun n j => rfl) 1
    have hl1 : lam' 1 = nx k := rfl
    have hl0 : lam' 0 = lam k := rfl
    rw [hl1, hl0, pow_one] at h
    have hA : Real.sqrt (∑ j, (nx k j - ls j) ^ 2 / w j) ≤ q * s k := by
      rw [hq, hs, ← Real.sqrt_mul (by linarith)]
      exact Real.sqrt_le_sqrt h
    -- noise
    have hsplit : ∑ j, (lam (k + 1) j - ls j) ^ 2 / w j =
        ∑ j, ((nx k j - ls j) / Real.sqrt (w j) + (lam (k + 1) j - nx k j) / Real.sqrt (w j)) ^ 2 :=
      Finset.sum_congr rfl fun j _ => by rw [hws j, ← add_div]; ring_nf
    have hterm : ∀ j, (lam (k + 1) j - nx k j) ^ 2 / w j ≤
        α ^ 2 * (w j * (obs k j - Gt j (xs (lam k))) ^ 2) := by
      intro j
      have hwj : w j ≠ 0 := (hw j).ne'
      have hle : (lam (k + 1) j - nx k j) ^ 2 ≤ (α * w j * (obs k j - Gt j (xs (lam k)))) ^ 2 := by
        rw [hstep k j]
        have h := abs_max_sub_max_le_abs (lam k j + α * w j * (obs k j - B j))
          (lam k j + α * w j * (Gt j (xs (lam k)) - B j)) 0
        rw [max_comm (lam k j + α * w j * (obs k j - B j)),
          max_comm (lam k j + α * w j * (Gt j (xs (lam k)) - B j))] at h
        have heq : lam k j + α * w j * (obs k j - B j) -
            (lam k j + α * w j * (Gt j (xs (lam k)) - B j)) =
            α * w j * (obs k j - Gt j (xs (lam k))) := by ring
        rw [heq] at h
        rw [← sq_abs, ← sq_abs (α * w j * _)]
        exact pow_le_pow_left₀ (abs_nonneg _) h 2
      have e : (α * w j * (obs k j - Gt j (xs (lam k)))) ^ 2 / w j =
          α ^ 2 * (w j * (obs k j - Gt j (xs (lam k))) ^ 2) := by
        field_simp
      rw [← e]
      exact div_le_div_of_nonneg_right hle (hw j).le
    have hB2 : Real.sqrt (∑ j, ((lam (k + 1) j - nx k j) / Real.sqrt (w j)) ^ 2) ≤ α * e k := by
      calc Real.sqrt (∑ j, ((lam (k + 1) j - nx k j) / Real.sqrt (w j)) ^ 2)
          = Real.sqrt (∑ j, (lam (k + 1) j - nx k j) ^ 2 / w j) := by
            simp only [← hws]
        _ ≤ Real.sqrt (∑ j, α ^ 2 * (w j * (obs k j - Gt j (xs (lam k))) ^ 2)) :=
            Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => hterm j)
        _ = α * Real.sqrt (∑ j, w j * (obs k j - Gt j (xs (lam k))) ^ 2) := by
            rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le]
        _ = α * e k := rfl
    have hA' : Real.sqrt (∑ j, ((nx k j - ls j) / Real.sqrt (w j)) ^ 2) ≤ q * s k := by
      simp only [← hws]; exact hA
    have := MNoisy.sqrt_sum_add_le (fun j => (nx k j - ls j) / Real.sqrt (w j))
      (fun j => (lam (k + 1) j - nx k j) / Real.sqrt (w j))
    change s (k + 1) ≤ _
    simp only [hs]
    rw [hsplit]
    linarith
  refine ⟨one, fun n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := one n
    have h2 : q * s n ≤ q * (q ^ n * s 0 + α * ∑ i ∈ Finset.range n, q ^ (n - 1 - i) * e i) :=
      mul_le_mul_of_nonneg_left ih hq0
    have hsum : ∑ i ∈ Finset.range (n + 1), q ^ (n + 1 - 1 - i) * e i =
        q * ∑ i ∈ Finset.range n, q ^ (n - 1 - i) * e i + e n := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [show n + 1 - 1 - i = (n - 1 - i) + 1 by omega, pow_succ]
        ring
      · simp
    change s (n + 1) ≤ q ^ (n + 1) * s 0 + α * ∑ i ∈ Finset.range (n + 1), q ^ (n + 1 - 1 - i) * e i
    rw [hsum]
    have e2 : q * (q ^ n * s 0 + α * ∑ i ∈ Finset.range n, q ^ (n - 1 - i) * e i) + α * e n =
        q ^ (n + 1) * s 0 + α * (q * ∑ i ∈ Finset.range n, q ^ (n - 1 - i) * e i + e n) := by ring
    linarith
