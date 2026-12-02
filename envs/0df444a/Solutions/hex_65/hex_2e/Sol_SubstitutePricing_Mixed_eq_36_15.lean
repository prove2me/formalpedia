-- Prove2me | solution 1 for SubstitutePricing.Mixed.eq_36_15
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:00:51.890962+00:00
-- url     : https://prove2.me/submissions/b6bacb86-114b-4594-836a-84725dbde906

import Definitions.hex_5c.hex_17.Def_SubstitutePricing_Mixed_Model
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

set_option autoImplicit false

private theorem nonnegative_exp_root (s : ℝ) (hs : 0 ≤ s) :
    ∃! x : ℝ, x * Real.exp x = s := by
  have hmono : StrictMonoOn (fun x : ℝ => x * Real.exp x) (Set.Ici 0) := by
    intro x hx y hy hxy
    exact (mul_lt_mul_of_pos_right hxy (Real.exp_pos x)).trans_le
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxy.le) hy)
  have htop : s ≤ s * Real.exp s := by
    calc
      s = s * 1 := (mul_one s).symm
      _ ≤ s * Real.exp s := mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr hs) hs
  have hcont : ContinuousOn (fun x : ℝ => x * Real.exp x) (Set.Icc 0 s) :=
    (continuous_id.mul Real.continuous_exp).continuousOn
  obtain ⟨x, hx, hxeq⟩ := intermediate_value_Icc hs hcont
    (show s ∈ Set.Icc (0 * Real.exp 0) (s * Real.exp s) from ⟨by simpa using hs, htop⟩)
  refine ⟨x, hxeq, ?_⟩
  intro y hy
  have hynonneg : 0 ≤ y := by
    by_contra hn
    have : y * Real.exp y < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hn) (Real.exp_pos y)
    linarith
  exact hmono.injOn hynonneg hx.1 (hy.trans hxeq.symm)

private theorem affine_exp_root (μ Θ C u σ : ℝ) (hμ : 0 < μ)
    (hΘ : 0 ≤ Θ) (hσ : 0 ≤ σ) :
    ∃! m : ℝ, ((1 + Θ) * (m / μ - 1) - C / μ) * Real.exp ((m + u) / μ) = σ := by
  let a : ℝ := 1 + Θ
  let r : ℝ := μ + C / a
  let k : ℝ := a * Real.exp ((r + u) / μ)
  have ha : 0 < a := by dsimp [a]; linarith
  have hk : 0 < k := mul_pos ha (Real.exp_pos _)
  have hμ0 : μ ≠ 0 := ne_of_gt hμ
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hk0 : k ≠ 0 := ne_of_gt hk
  have heq (m : ℝ) :
      ((1 + Θ) * (m / μ - 1) - C / μ) * Real.exp ((m + u) / μ) =
        k * (((m - r) / μ) * Real.exp ((m - r) / μ)) := by
    have hsplit : (m + u) / μ = (m - r) / μ + (r + u) / μ := by ring
    have hfactor : (1 + Θ) * (m / μ - 1) - C / μ = a * ((m - r) / μ) := by
      dsimp [r]
      change a * (m / μ - 1) - C / μ = a * ((m - (μ + C / a)) / μ)
      field_simp
      <;> ring
    rw [hsplit, Real.exp_add, hfactor]
    dsimp [k]
    ring
  obtain ⟨x, hx, huniq⟩ := nonnegative_exp_root (σ / k) (div_nonneg hσ hk.le)
  have hrecover : (μ * x + r - r) / μ = x := by field_simp; ring
  refine ⟨μ * x + r, ?_, ?_⟩
  · dsimp only
    rw [heq, hrecover, hx]
    field_simp
  · intro y hy
    have hyroot : ((y - r) / μ) * Real.exp ((y - r) / μ) = σ / k := by
      rw [heq] at hy
      exact (eq_div_iff hk0).2 (by simpa [mul_comm] using hy)
    have hyx := huniq ((y - r) / μ) hyroot
    have : y - r = x * μ := (div_eq_iff hμ0).mp hyx
    linarith

open SubstitutePricing.Mixed

theorem solution (M : Model) (hM : M.Assumptions) (t : ℕ) (x : Fin M.n → ℕ) :
    (∀ m : ℝ, M.lhs15 t x m =
      ((1 + M.Θ x) * (m / M.μ - 1) - (∑ j ∈ M.S2 x, M.θ j * M.v t j x) / M.μ) *
        Real.exp ((m + M.u0) / M.μ)) ∧
    (∀ Θ C u σ : ℝ, 0 ≤ Θ → 0 ≤ σ →
      ∃! m : ℝ, ((1 + Θ) * (m / M.μ - 1) - C / M.μ) * Real.exp ((m + u) / M.μ) = σ) := by
  constructor
  · intro m
    have hexp (j : Fin M.n) : Real.exp ((m + M.uf j) / M.μ) =
        M.θ j * Real.exp ((m + M.u0) / M.μ) := by
      dsimp [Model.uf, Model.θ]
      rw [← Real.exp_add]
      congr 1
      ring
    have hsum : (∑ j ∈ M.S2 x,
        ((m - M.v t j x) / M.μ - 1) * Real.exp ((m + M.uf j) / M.μ)) =
        ((∑ j ∈ M.S2 x, M.θ j) * (m / M.μ - 1) -
          (∑ j ∈ M.S2 x, M.θ j * M.v t j x) / M.μ) * Real.exp ((m + M.u0) / M.μ) := by
      calc
        _ = ∑ j ∈ M.S2 x,
            (M.θ j * (m / M.μ - 1) - (M.θ j * M.v t j x) / M.μ) *
              Real.exp ((m + M.u0) / M.μ) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [hexp]
          ring
        _ = _ := by
          simp only [Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_div, sub_mul]
    rw [Model.lhs15, hsum, Model.Θ]
    ring
  · intro Θ C u σ hΘ hσ
    exact affine_exp_root M.μ Θ C u σ hM.mu_pos hΘ hσ
