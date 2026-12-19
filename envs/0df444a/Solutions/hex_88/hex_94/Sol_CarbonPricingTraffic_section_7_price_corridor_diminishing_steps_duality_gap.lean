-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_diminishing_steps_duality_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:28:09.45038+00:00
-- url     : https://prove2.me/submissions/a72f4981-b682-4c17-80b3-5a02db18b629

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_46.hex_4c.Thm_CarbonPricingTraffic_section_7_price_corridor_variable_steps_duality_gap

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ)
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (c : ℝ) (hc : 0 < c) (hcC : 2 * c * (∑ j, ∑ ip, g j ip ^ 2) ≤ μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, lo j ≤ lam 0 j ∧ lam 0 j ≤ hi j)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + c / Real.sqrt ((k : ℝ) + 1) *
        (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    let ψ : (J → ℝ) → ℝ := fun l =>
      sInf ((fun y => Φ y + ∑ j, l j * Inst.totalExt (Inst.constExt g) j y) '' N.feasible) -
        ∑ j, l j * B j
    ∀ n : ℕ, 0 < n →
      0 ≤ ψ ls - ψ (lam n) ∧
      ψ ls - ψ (lam n) ≤ (∑ j, (lam 0 j - ls j) ^ 2) / (2 * c * Real.sqrt n) := by
  intro ψ n hn
  obtain ⟨α, hαdef⟩ : ∃ α : ℕ → ℝ, α = fun k : ℕ => c / Real.sqrt ((k : ℝ) + 1) := ⟨_, rfl⟩
  have hαk : ∀ k, α k = c / Real.sqrt ((k : ℝ) + 1) := fun k => by rw [hαdef]
  have hsq1 : ∀ k : ℕ, 1 ≤ Real.sqrt ((k : ℝ) + 1) := fun k => by
    rw [Real.one_le_sqrt]; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
  have hα : ∀ k, 0 < α k := fun k => by
    rw [hαk]; exact div_pos hc (lt_of_lt_of_le one_pos (hsq1 k))
  have hC0 : 0 ≤ ∑ j, ∑ ip, g j ip ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hαle : ∀ k, α k ≤ c := fun k => by
    rw [hαk, div_le_iff₀ (lt_of_lt_of_le one_pos (hsq1 k))]
    nlinarith [hsq1 k]
  have hαC : ∀ k, 2 * α k * (∑ j, ∑ ip, g j ip ^ 2) ≤ μ := fun k =>
    le_trans (mul_le_mul_of_nonneg_right (by linarith [hαle k]) hC0) hcC
  have hstep' : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + α k * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) := by
    intro k j; rw [hαk]; exact hstep k j
  obtain ⟨-, -, hgap⟩ := section_7_price_corridor_variable_steps_duality_gap N τ μ hμ
    hsm Φ hΦ g B xs hxs ls xstar hxstar lo hi hlo hlsb hup hdown α hα hαC lam h0 hstep'
  obtain ⟨hnonneg, hrate⟩ := hgap n
  -- the accumulated step is at least c √n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  have hAlow : c * Real.sqrt n ≤ ∑ k ∈ Finset.range n, α k := by
    have hterm : ∀ k ∈ Finset.range n, c / Real.sqrt n ≤ α k := by
      intro k hk
      rw [hαk]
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
  refine ⟨hnonneg, ?_⟩
  rw [le_div_iff₀ (by positivity)]
  have h2 := mul_le_mul_of_nonneg_left hAlow hnonneg
  have e : (ψ ls - ψ (lam n)) * (2 * c * Real.sqrt n) =
      2 * ((ψ ls - ψ (lam n)) * (c * Real.sqrt n)) := by ring
  have e2 : (ψ ls - ψ (lam n)) * ∑ k ∈ Finset.range n, α k =
      (∑ k ∈ Finset.range n, α k) * (ψ ls - ψ (lam n)) := by ring
  linarith
