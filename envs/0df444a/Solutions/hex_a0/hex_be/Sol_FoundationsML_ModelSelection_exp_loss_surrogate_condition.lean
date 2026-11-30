-- Prove2me | solution 1 for FoundationsML.ModelSelection.exp_loss_surrogate_condition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:12:25.536499+00:00
-- url     : https://prove2.me/submissions/8795b8ca-4c26-4073-8e64-803ca5114a1a

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise

open FoundationsML.ModelSelection in
theorem solution {X : Type*} (η : X → ℝ) (x : X) (hη : η x ∈ Set.Icc (0 : ℝ) 1) (u : ℝ)
    (hmin : ∀ v, PhiLossPointwise η Real.exp x u ≤ PhiLossPointwise η Real.exp x v) :
    |BayesScore η x| ^ (2 : ℝ) ≤ (1 / Real.sqrt 2) ^ (2 : ℝ) *
      (PhiLossPointwise η Real.exp x 0 - PhiLossPointwise η Real.exp x u) := by
  obtain ⟨h0, h1⟩ := hη
  simp only [PhiLossPointwise, BayesScore] at hmin ⊢
  rw [Real.rpow_two, Real.rpow_two, sq_abs, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  simp only [neg_zero, Real.exp_zero, mul_one]
  set a := η x
  rcases eq_or_lt_of_le h0 with ha | ha
  · exfalso
    have := hmin (u - 1)
    rw [← ha] at this
    have h2 : Real.exp u ≤ Real.exp (u - 1) := by linarith
    have := Real.exp_le_exp.1 h2; linarith
  rcases eq_or_lt_of_le h1 with hb | hb
  · exfalso
    have := hmin (u + 1)
    rw [hb] at this
    have h2 : Real.exp (-u) ≤ Real.exp (-(u + 1)) := by linarith
    have := Real.exp_le_exp.1 h2; linarith
  have hb' : 0 < 1 - a := by linarith
  set sa := Real.sqrt a
  set sb := Real.sqrt (1 - a)
  have hsa : 0 < sa := Real.sqrt_pos.2 ha
  have hsb : 0 < sb := Real.sqrt_pos.2 hb'
  have esa : sa ^ 2 = a := Real.sq_sqrt ha.le
  have esb : sb ^ 2 = 1 - a := Real.sq_sqrt hb'.le
  have hv := hmin (Real.log sa - Real.log sb)
  have e1 : Real.exp (Real.log sa - Real.log sb) = sa / sb := by
    rw [Real.exp_sub, Real.exp_log hsa, Real.exp_log hsb]
  have e2 : Real.exp (-(Real.log sa - Real.log sb)) = sb / sa := by
    rw [neg_sub, Real.exp_sub, Real.exp_log hsa, Real.exp_log hsb]
  rw [e1, e2] at hv
  have e3 : a * (sb / sa) + (1 - a) * (sa / sb) = 2 * (sa * sb) := by
    have : a * (sb / sa) = sa * sb := by rw [← esa]; field_simp
    have h' : (1 - a) * (sa / sb) = sa * sb := by rw [← esb]; field_simp
    rw [this, h']; ring
  rw [e3] at hv
  have hp : (sa * sb) ^ 2 = a * (1 - a) := by rw [mul_pow, esa, esb]
  nlinarith [sq_nonneg (sa * sb - 1 / 2)]
