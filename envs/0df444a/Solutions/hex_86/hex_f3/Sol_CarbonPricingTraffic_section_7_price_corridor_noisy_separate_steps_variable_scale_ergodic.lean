-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_noisy_separate_steps_variable_scale_ergodic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:29:42.57906+00:00
-- url     : https://prove2.me/submissions/56bd1392-4fec-4915-86d8-d8e8b5f6b94a

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_35.hex_39.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_separate_steps_variable_scale_summable

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (α : ℕ → ℝ) (hα : ∀ k, 0 < α k) (hαC : ∀ k, α k * ∑ j, w j * ∑ ip, g j ip ^ 2 ≤ μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α k * w j * (obs k j - B j))))
    (S : ℝ) (hS : ∀ n, ∑ k ∈ Finset.range n, α k *
        Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ S)
    (n : ℕ) (hn : 0 < n) :
    let A := ∑ k ∈ Finset.range n, α k
    let xbar : N.Flow := fun ip => (∑ k ∈ Finset.range n, α k * xs (lam k) ip) / A
    A * μ * ∑ ip, (xbar ip - xstar ip) ^ 2 ≤
      (Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) + S) ^ 2 + 2 * S ^ 2 := by
  intro A xbar
  have hsumb := section_7_price_corridor_noisy_separate_steps_variable_scale_summable N τ μ hμ hsm
    g B w hw α hα hαC xs hxs ls xstar hxstar lo hi hlo hlsb hup hdown lam h0 obs hstep S hS
  have hA : 0 < A := Finset.sum_pos (fun k _ => hα k) ⟨0, by simp; omega⟩
  -- weighted Jensen, coordinatewise
  have hpt : ∀ ip, A * (xbar ip - xstar ip) ^ 2 ≤
      ∑ k ∈ Finset.range n, α k * (xs (lam k) ip - xstar ip) ^ 2 := by
    intro ip
    have hx : xbar ip - xstar ip = (∑ k ∈ Finset.range n, α k * (xs (lam k) ip - xstar ip)) / A := by
      simp only [xbar, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      field_simp
      simp only [A]; ring
    rw [hx, div_pow]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun k => Real.sqrt (α k))
      (fun k => Real.sqrt (α k) * (xs (lam k) ip - xstar ip))
    have e1 : ∀ k, Real.sqrt (α k) * (Real.sqrt (α k) * (xs (lam k) ip - xstar ip)) =
        α k * (xs (lam k) ip - xstar ip) := by
      intro k; rw [← mul_assoc, Real.mul_self_sqrt (hα k).le]
    have e2 : ∀ k, Real.sqrt (α k) ^ 2 = α k := fun k => Real.sq_sqrt (hα k).le
    have e3 : ∀ k, (Real.sqrt (α k) * (xs (lam k) ip - xstar ip)) ^ 2 =
        α k * (xs (lam k) ip - xstar ip) ^ 2 := by
      intro k; rw [mul_pow, e2]
    simp only [e1, e2, e3] at hcs
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hsum : A * ∑ ip, (xbar ip - xstar ip) ^ 2 ≤
      ∑ k ∈ Finset.range n, α k * ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 := by
    calc A * ∑ ip, (xbar ip - xstar ip) ^ 2 = ∑ ip, A * (xbar ip - xstar ip) ^ 2 :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ ip, ∑ k ∈ Finset.range n, α k * (xs (lam k) ip - xstar ip) ^ 2 :=
          Finset.sum_le_sum fun ip _ => hpt ip
      _ = ∑ k ∈ Finset.range n, ∑ ip, α k * (xs (lam k) ip - xstar ip) ^ 2 := Finset.sum_comm
      _ = ∑ k ∈ Finset.range n, α k * ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 := by
          simp only [Finset.mul_sum]
  have h := hsumb n
  have := mul_le_mul_of_nonneg_left hsum hμ.le
  nlinarith
