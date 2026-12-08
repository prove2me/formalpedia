-- Prove2me | solution 2 for PositivityTheory.Rg.Sw.AbsSt.DF.continuous_evX
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:29:55.927018+00:00
-- url     : https://prove2.me/submissions/a8668dc7-4134-40e1-b9e2-f12abc2cf5d3

import Mathlib
import Definitions.hex_86.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_GaussPart
import Definitions.hex_5e.hex_fc.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsRestExtra
import Definitions.hex_49.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ContinuousEvX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.DF
open PositivityTheory.Rg.Sw
variable {m n : ℕ}
theorem solution (P : PX m n) : Continuous fun x : Fin m → Fin n → ℂ => evX P x := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold evX; first | fun_prop | continuity | measurability | simp_all | aesop)
