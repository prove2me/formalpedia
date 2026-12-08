-- Prove2me | solution 2 for continuous_dirDeriv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:42:38.143437+00:00
-- url     : https://prove2.me/submissions/21b13eca-b687-40c3-bbf4-1313a11aa197

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
variable {h : ℂ → ℝ}
theorem solution (hh : ContDiff ℝ 1 h) (v : ℂ) : Continuous (dirDeriv h v) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold dirDeriv; first | fun_prop | continuity | measurability | simp_all | aesop)
