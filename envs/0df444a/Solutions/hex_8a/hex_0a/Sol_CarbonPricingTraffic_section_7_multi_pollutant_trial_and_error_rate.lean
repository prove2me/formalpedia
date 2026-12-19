-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:00:36.783609+00:00
-- url     : https://prove2.me/submissions/1c5d72ec-67d9-409b-8aae-2f063c282c58

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_10.hex_3b.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (α : ℝ) (hα : 0 < α)
    (hαC : α * ∑ j, ∑ ip, g j ip ^ 2 < 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))
    (n : ℕ) (hn : 0 < n) :
    ∃ k < n,
      α * (2 * μ - α * ∑ j, ∑ ip, g j ip ^ 2) * n * ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 ≤
        ∑ j, (lam 0 j - ls j) ^ 2 ∧
      ∀ j, α * (2 * μ - α * ∑ j, ∑ ip, g j ip ^ 2) * n *
          (max 0 (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)) ^ 2 ≤
        (∑ ip, g j ip ^ 2) * ∑ j, (lam 0 j - ls j) ^ 2 := by
  obtain ⟨hF, -⟩ := section_7_multi_pollutant_trial_and_error N τ μ hμ hsm g B α hα xs hxs
    ls hls xstar hxstar hB hcs lam h0 hstep
  set C := ∑ j, ∑ ip, g j ip ^ 2
  set c := α * (2 * μ - α * C) with hcdef
  have hc : 0 < c := mul_pos hα (by linarith)
  set D : ℕ → ℝ := fun k => ∑ j, (lam k j - ls j) ^ 2
  set E : ℕ → ℝ := fun k => ∑ ip, (xs (lam k) ip - xstar ip) ^ 2
  have hE0 : ∀ k, 0 ≤ E k := fun k => Finset.sum_nonneg fun ip _ => sq_nonneg _
  have hD0 : ∀ k, 0 ≤ D k := fun k => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hpart : ∀ m, c * ∑ k ∈ Finset.range m, E k ≤ D 0 - D m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add]
      have := hF m
      change D (m + 1) ≤ D m - c * E m at this
      linarith
  -- some round has small flow distance
  obtain ⟨k, hk, hkmin⟩ : ∃ k < n, c * n * E k ≤ D 0 := by
    by_contra hne
    push Not at hne
    have hsum : D 0 * n < c * n * ∑ k ∈ Finset.range n, E k := by
      have : ∑ k ∈ Finset.range n, D 0 < ∑ k ∈ Finset.range n, c * n * E k :=
        Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hn.ne')
          fun k hk => hne k (Finset.mem_range.mp hk)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at this
      linarith
    have := hpart n
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    nlinarith [hD0 n]
  refine ⟨k, hk, hkmin, fun j => ?_⟩
  set x := xs (lam k)
  have hdiff : Inst.totalExt (Inst.constExt g) j x - Inst.totalExt (Inst.constExt g) j xstar =
      ∑ ip, g j ip * (x ip - xstar ip) := by
    simp only [Inst.totalExt, Inst.constExt, ← Finset.sum_sub_distrib, mul_sub]
  have hcsq : (Inst.totalExt (Inst.constExt g) j x - Inst.totalExt (Inst.constExt g) j xstar) ^ 2
      ≤ (∑ ip, g j ip ^ 2) * E k := by
    rw [hdiff]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hmax : (max 0 (Inst.totalExt (Inst.constExt g) j x - B j)) ^ 2 ≤
      (Inst.totalExt (Inst.constExt g) j x - Inst.totalExt (Inst.constExt g) j xstar) ^ 2 := by
    rcases le_total (Inst.totalExt (Inst.constExt g) j x - B j) 0 with h | h
    · rw [max_eq_left h]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]; exact sq_nonneg _
    · rw [max_eq_right h]
      have := hB j
      exact pow_le_pow_left₀ h (by linarith) 2
  have hKj : 0 ≤ ∑ ip, g j ip ^ 2 := Finset.sum_nonneg fun ip _ => sq_nonneg _
  have hcn : 0 ≤ c * n := by positivity
  calc c * n * (max 0 (Inst.totalExt (Inst.constExt g) j x - B j)) ^ 2
      ≤ c * n * ((∑ ip, g j ip ^ 2) * E k) :=
        mul_le_mul_of_nonneg_left (hmax.trans hcsq) hcn
    _ = (∑ ip, g j ip ^ 2) * (c * n * E k) := by ring
    _ ≤ (∑ ip, g j ip ^ 2) * D 0 := mul_le_mul_of_nonneg_left hkmin hKj
