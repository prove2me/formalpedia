-- Prove2me | solution 1 for BondVoting.Sybil.equation_5
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T11:14:50.06125+00:00
-- url     : https://prove2.me/submissions/876405a6-a70e-4ac5-b3a0-d180d13b282d

import Mathlib
import Definitions.hex_ca.hex_52.Def_BondVoting_Sybil_Model

open BondVoting.Sybil

theorem solution (r θ u ri q t : ℝ) (ht : 0 < t) :
    bondVote r q t = q * Real.exp (r * t) ∧
      bondPayoff r θ u ri q t = |u| * θ * q * Real.exp (r * t) - q * (Real.exp (ri * t) - 1) := by
  have hV : bondVote r q t = q * Real.exp (r * t) := by
    simp only [bondVote, bondPrice, if_pos ht, Real.exp_neg, div_inv_eq_mul]
  have hP : Real.exp (r * t) * bondPrice r t = 1 := by
    rw [bondPrice, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  refine ⟨hV, ?_⟩
  rw [bondPayoff, if_pos ht, hV]
  linear_combination (-(q * (Real.exp (ri * t) - 1))) * hP
