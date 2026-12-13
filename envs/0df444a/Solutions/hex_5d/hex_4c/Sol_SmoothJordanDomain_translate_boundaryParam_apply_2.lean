-- Prove2me | solution 2 for SmoothJordanDomain.translate_boundaryParam_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:11.039925+00:00
-- url     : https://prove2.me/submissions/83df1c78-502e-4471-9113-18b9f28d7192

import Definitions.hex_90.hex_f9.Def_Operator_Crouzeix_SmoothApprox
import Mathlib.Analysis.Convex.ContinuousLinearEquiv
import Definitions.hex_62.hex_f4.Def_Operator_Crouzeix_SmoothJordanAffine
set_option autoImplicit false
open Complex Metric Set
open scoped ContDiff
open SmoothJordanDomain
theorem solution (Omega : SmoothJordanDomain)
    (c : ℂ) (t : ℝ) :
    (Omega.translate c).boundaryParam t = c + Omega.boundaryParam t := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold Omega.translate; try unfold boundaryParam; try unfold Omega.boundaryParam; first | rfl | simp_all | ring | omega | grind | aesop)
