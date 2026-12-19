-- Prove2me | solution 1 for RobustTechReg.example_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:43:54.89266+00:00
-- url     : https://prove2.me/submissions/6ebc32d0-153e-4433-ae15-18a18b000705

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_d3.hex_47.Def_RobustTechReg_InducesWeakOptimism
import Definitions.hex_ea.hex_23.Def_RobustTechReg_crraPayoff

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open RobustTechReg

noncomputable section

private lemma marginal (γ c : ℝ) :
    HasDerivAt (fun t : ℝ => crra γ (Real.exp (c * t))) c 0 := by
  by_cases h : γ = 1
  · simpa [crra, h] using (hasDerivAt_id' (0 : ℝ)).const_mul c
  · simp only [crra, if_neg h, ← Real.exp_mul]
    have d := (((((hasDerivAt_id' (0 : ℝ)).const_mul c).mul_const (1 - γ)).exp).sub_const 1).div_const (1 - γ)
    simpa [mul_div_cancel_right₀ _ (sub_ne_zero.mpr (Ne.symm h))] using d

private lemma marginalLimit {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt f d 0) (hz : f 0 = 0) :
    Tendsto (fun t => t⁻¹ * f t) (𝓝[>] 0) (𝓝 d) := by
  simpa [hz, smul_eq_mul] using hd.tendsto_slope_zero_right

theorem solution {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (γP γA a b α : ℝ)
    (hγA : 1 ≤ γA) (hγ : γA < γP) (ha : 0 < a) (hb : 0 < b) (hα : 0 < α)
    (hprior : 0 < M.prior ∧ M.prior < 1) (hMv : M.v = crraPayoff γP a b)
    (hcond : ∃ g : ℝ → ℝ, StrictMono g ∧ ConvexOn ℝ Set.univ g ∧ ∀ l : ℝ, 0 ≤ l →
      (crraPayoff γA a b).good l - α * l = g (M.v.good l) ∧
        (crraPayoff γA a b).bad l - α * l = g (M.v.bad l))
    (Ls : ℝ → TechSpace) (hLs : ∀ x, 0 < x → (Ls x).carrier = Set.Icc 0 x)
    (S : (x : ℝ) → Setting M (Ls x)) (hS : ∀ x, NoPrincipalLearning (S x)) :
    Tendsto (fun x => worstL (S x) (crraPayoff γA a b) (linearTax (Ls x) α)) atTop (𝓝 ⊥) ↔
      (1 + a / b) * (γA - 1) < γP - 1 := by
  obtain ⟨g, _, hconv, h⟩ := hcond
  have hzero (γ : ℝ) : crra γ 1 = 0 := by simp [crra]
  have gz : g 0 = 0 := by simpa [M.hv.good_zero, crraPayoff, hzero] using (h 0 le_rfl).1.symm
  let good := fun t => (crraPayoff γA a b).good t - α * t
  let bad := fun t => (crraPayoff γA a b).bad t - α * t
  have d₁ : HasDerivAt good (a - α) 0 := by
    simpa [good, crraPayoff] using (marginal γA a).fun_sub ((hasDerivAt_id' (0 : ℝ)).const_mul α)
  have d₂ : HasDerivAt bad (-b - α) 0 := by
    simpa [bad, crraPayoff] using (marginal γA (-b)).fun_sub ((hasDerivAt_id' (0 : ℝ)).const_mul α)
  have d₃ : HasDerivAt M.v.good a 0 := by rw [hMv]; exact marginal γP a
  have d₄ : HasDerivAt M.v.bad (-b) 0 := by simpa [hMv, crraPayoff] using marginal γP (-b)
  have t₁ := marginalLimit d₁ (by simp [good, crraPayoff, hzero])
  have t₂ := marginalLimit d₂ (by simp [bad, crraPayoff, hzero])
  have t₃ := marginalLimit d₃ M.hv.good_zero
  have t₄ := marginalLimit d₄ M.hv.bad_zero
  have slopes : -(-b - α) * a ≤ (a - α) * -(-b) := by
    apply le_of_tendsto_of_tendsto (t₂.neg.mul t₃) (t₁.mul t₄.neg)
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    have h0 : (0 : ℝ) ∈ Set.Ici 0 := Set.mem_Ici.mpr le_rfl
    have hx : M.v.bad t < 0 := (M.hv.bad_strictAnti h0 (Set.mem_Ici.mpr ht.le) ht).trans_eq M.hv.bad_zero
    have hz : 0 < M.v.good t := M.hv.good_zero.symm.trans_lt (M.hv.good_strictMono h0 (Set.mem_Ici.mpr ht.le) ht)
    have hi := hconv.slope_mono_adjacent (Set.mem_univ _) (Set.mem_univ _) hx hz
    rw [gz, ← (h t ht.le).2, ← (h t ht.le).1] at hi
    have hbnd := (div_le_div_iff₀ (sub_pos.mpr hx) (sub_pos.mpr hz)).mp hi
    change -(t⁻¹ * bad t) * (t⁻¹ * M.v.good t) ≤ t⁻¹ * good t * -(t⁻¹ * M.v.bad t)
    dsimp [bad, good]
    linarith only [mul_le_mul_of_nonneg_left hbnd (sq_nonneg t⁻¹)]
  exfalso
  nlinarith [mul_pos hα ha, mul_pos hα hb]
