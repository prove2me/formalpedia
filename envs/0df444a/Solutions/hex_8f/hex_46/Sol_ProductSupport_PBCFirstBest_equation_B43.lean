-- Prove2me | solution 1 for ProductSupport.PBCFirstBest.equation_B43
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:42:21.858846+00:00
-- url     : https://prove2.me/submissions/1c9c3c24-3d0e-40b1-8e2a-333ccb5205a5

import Mathlib
import Definitions.hex_4b.hex_c5.Def_ProductSupport_PBCFirstBest_Model

open ProductSupport.PBCFirstBest

private lemma binding_payoff (P : Params) (lam rate M mu : ℝ)
    (hmu : 0 < mu) (hrate : rate < mu) :
    custPayoff P lam ⟨vBinding P rate M mu, mu⟩ =
      M * (mu - lam) / (mu - rate) := by
  have hd : 0 < mu - rate := sub_pos.mpr hrate
  simp only [custPayoff, vBinding, uptime]
  rw [show rate - mu = -(mu - rate) by ring]
  field_simp
  ring

theorem solution (P : Params) (hS : P.Standing) (muL muH : ℝ)
    (hmuL : P.lamH < muL) (hmuH : P.lamH < muH) :
    (custPayoff P P.lamL ⟨vBinding P P.lamL P.ML muL, muL⟩ -
        custPayoff P P.lamL ⟨vBinding P P.lamH P.MH muH, muH⟩ ≥ 0 ∧
      custPayoff P P.lamH ⟨vBinding P P.lamH P.MH muH, muH⟩ -
        custPayoff P P.lamH ⟨vBinding P P.lamL P.ML muL, muL⟩ ≥ 0) ↔
      (muH - P.lamL) / (muH - P.lamH) ≤ P.ML / P.MH ∧
      P.ML / P.MH ≤ (muL - P.lamL) / (muL - P.lamH) := by
  obtain ⟨_, _, _, hL, hLH, _, _, hM, _⟩ := hS
  have posL := (hL.trans hLH).trans hmuL
  have posH := (hL.trans hLH).trans hmuH
  have dLL := sub_pos.mpr (hLH.trans hmuL)
  have dLH := sub_pos.mpr hmuL
  have dHH := sub_pos.mpr hmuH
  rw [binding_payoff P P.lamL P.lamL P.ML muL posL (hLH.trans hmuL),
      binding_payoff P P.lamL P.lamH P.MH muH posH hmuH,
      binding_payoff P P.lamH P.lamH P.MH muH posH hmuH,
      binding_payoff P P.lamH P.lamL P.ML muL posL (hLH.trans hmuL),
      mul_div_cancel_right₀ _ dLL.ne', mul_div_cancel_right₀ _ dHH.ne']
  simp only [ge_iff_le, sub_nonneg, div_le_div_iff₀ dHH hM, div_le_div_iff₀ hM dLH,
    div_le_iff₀ dHH, div_le_iff₀ dLL, mul_comm]
