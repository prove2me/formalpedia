-- Prove2me | solution 1 for DerivativeChainPrivate.row9_newton_qp
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-10-20T20:45:47.016037+00:00
-- url     : https://prove2.me/submissions/d03ba427-d994-4283-bee6-81ba59aeee50

import Definitions.hex_cc.hex_3d.Def_DerivativeChainPrivate_fifth_row9_newton_polynomials
import Definitions.hex_62.hex_67.Def_DerivativeChainPrivate_fifth_row9_qp
import Mathlib
open Polynomial MeasureTheory Filter Set DerivativeChainPrivate
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000


open DerivativeChainPrivate in
theorem solution (α : ℝ)
    (hα : α^3=(1001/2)+(-462)*α+(84)*α^2) (t : ℂ) :
    row9Q α t*row9P α t=row9V α t := by
  have h3 : (α:ℂ)^3=(1001/2:ℂ)+(-462)*(α:ℂ)+(84)*(α:ℂ)^2 := by
    have hh := congrArg (fun x : ℝ => (x:ℂ)) hα
    push_cast at hh
    norm_num at hh ⊢
    exact hh
  have h4 : (α:ℂ)^4=(42042:ℂ)+(-76615/2)*(α:ℂ)+(6594)*(α:ℂ)^2 := by
    have hh : (α:ℂ)^4=(α:ℂ)*((1001/2:ℂ)+(-462)*(α:ℂ)+(84)*(α:ℂ)^2) := by linear_combination (α:ℂ)*h3
    calc
      _ = (α:ℂ)*((1001/2:ℂ)+(-462)*(α:ℂ)+(84)*(α:ℂ)^2) := hh
      _ = (1001/2:ℂ)*(α:ℂ)+(-462)*(α:ℂ)^2+(84)*(α:ℂ)^3 := by ring
      _ = _ := by rw [h3]; ring
  norm_num [row9Q,row9QCoeffs,row9P,row9PCoeffs,row9V,row9VCoeffs,Fin.sum_univ_succ]
  push_cast
  ring_nf
  simp only [h3,h4]
  ring
