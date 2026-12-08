-- Prove2me | solution 2 for Eden.continuous_singularWeight
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:10:18.554475+00:00
-- url     : https://prove2.me/submissions/dede5901-c632-4f55-8f05-26b61b3269df

import Definitions.hex_48.hex_d5.Def_Eden_SingularValues
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.Compact
import Definitions.hex_e3.hex_d5.Def_Eden_SingularValueFunction
set_option autoImplicit true
noncomputable section
open Set
open Eden
theorem solution (i : ℕ) : Continuous (singularWeight i) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold singularWeight; first | fun_prop | continuity | measurability | simp_all | aesop)
