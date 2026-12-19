-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_noisy_separate_steps_diminishing_scale_average_flow_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:33:14.622587+00:00
-- url     : https://prove2.me/submissions/21564464-1cb8-47b5-ac27-e23e1dbcdb10

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_86.hex_f3.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_separate_steps_variable_scale_ergodic

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (c : ℝ) (hc : 0 < c) (hcC : c * ∑ j, w j * ∑ ip, g j ip ^ 2 ≤ μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + c / Real.sqrt ((k : ℝ) + 1) * w j * (obs k j - B j))))
    (S : ℝ) (hS : ∀ n, ∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1) *
        Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ S) :
    ∀ n : ℕ, 0 < n →
      let A := ∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1)
      let xbar : N.Flow := fun ip =>
        (∑ k ∈ Finset.range n, c / Real.sqrt ((k : ℝ) + 1) * xs (lam k) ip) / A
      ∑ ip, (xbar ip - xstar ip) ^ 2 ≤
        ((Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) + S) ^ 2 + 2 * S ^ 2) /
          (μ * c * Real.sqrt n) := by
  intro n hn A xbar
  obtain ⟨η, hηdef⟩ : ∃ η : ℕ → ℝ, η = fun k : ℕ => c / Real.sqrt ((k : ℝ) + 1) := ⟨_, rfl⟩
  have hηk : ∀ k, η k = c / Real.sqrt ((k : ℝ) + 1) := fun k => by rw [hηdef]
  have hsq1 : ∀ k : ℕ, 1 ≤ Real.sqrt ((k : ℝ) + 1) := fun k => by
    rw [Real.one_le_sqrt]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  have hη : ∀ k, 0 < η k := fun k => by
    rw [hηk]; exact div_pos hc (lt_of_lt_of_le one_pos (hsq1 k))
  have hC0 : 0 ≤ ∑ j, w j * ∑ ip, g j ip ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hw j).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hηle : ∀ k, η k ≤ c := fun k => by
    rw [hηk, div_le_iff₀ (lt_of_lt_of_le one_pos (hsq1 k))]
    nlinarith [hsq1 k]
  have hηC : ∀ k, η k * ∑ j, w j * ∑ ip, g j ip ^ 2 ≤ μ := fun k =>
    (mul_le_mul_of_nonneg_right (hηle k) hC0).trans hcC
  have hstep' : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + η k * w j * (obs k j - B j))) := by
    intro k j; rw [hηk]; exact hstep k j
  have hS' : ∀ n, ∑ k ∈ Finset.range n, η k *
      Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ S := by
    intro n; simp only [hηk]; exact hS n
  -- the accumulated step scale is at least c √n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  have hAlow : c * Real.sqrt n ≤ ∑ k ∈ Finset.range n, η k := by
    have hterm : ∀ k ∈ Finset.range n, c / Real.sqrt n ≤ η k := by
      intro k hk
      rw [hηk]
      have hk' : (k : ℝ) + 1 ≤ n := by
        have := Finset.mem_range.1 hk; exact_mod_cast this
      exact div_le_div_of_nonneg_left hc.le (lt_of_lt_of_le one_pos (hsq1 k))
        (Real.sqrt_le_sqrt hk')
    have h := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    have e : (n : ℝ) * (c / Real.sqrt n) = c * Real.sqrt n := by
      rw [mul_div_assoc', div_eq_iff hsn.ne']
      rw [mul_assoc, Real.mul_self_sqrt hnpos.le]; ring
    linarith
  have hAeq : A = ∑ k ∈ Finset.range n, η k := by simp only [A, hηk]
  have hxeq : xbar = fun ip => (∑ k ∈ Finset.range n, η k * xs (lam k) ip) /
      ∑ k ∈ Finset.range n, η k := by
    funext ip; simp only [xbar, hηk, A]
  have h := section_7_price_corridor_noisy_separate_steps_variable_scale_ergodic N τ μ hμ
    hsm g B w hw η hη hηC xs hxs ls xstar hxstar lo hi hlo hlsb hup hdown lam h0 obs hstep' S hS' n hn
  simp only [] at h
  have e : A * μ * ∑ ip, (xbar ip - xstar ip) ^ 2 = (∑ k ∈ Finset.range n, η k) * μ *
      ∑ ip, ((∑ k ∈ Finset.range n, η k * xs (lam k) ip) / ∑ k ∈ Finset.range n, η k -
        xstar ip) ^ 2 := by rw [hAeq, hxeq]
  have h' : A * μ * ∑ ip, (xbar ip - xstar ip) ^ 2 ≤
      (Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) + S) ^ 2 + 2 * S ^ 2 := by rw [e]; exact h
  rw [← hAeq] at hAlow
  have hE : 0 ≤ ∑ ip, (xbar ip - xstar ip) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h4 : c * Real.sqrt n * (μ * ∑ ip, (xbar ip - xstar ip) ^ 2) ≤
      A * (μ * ∑ ip, (xbar ip - xstar ip) ^ 2) :=
    mul_le_mul_of_nonneg_right hAlow (mul_nonneg hμ.le hE)
  rw [le_div_iff₀ (by positivity)]
  have e1 : (∑ ip, (xbar ip - xstar ip) ^ 2) * (μ * c * Real.sqrt n) =
      c * Real.sqrt n * (μ * ∑ ip, (xbar ip - xstar ip) ^ 2) := by ring
  have e2 : A * (μ * ∑ ip, (xbar ip - xstar ip) ^ 2) = A * μ * ∑ ip, (xbar ip - xstar ip) ^ 2 := by ring
  linarith
