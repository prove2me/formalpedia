-- Prove2me | solution 2 for PositivityTheory.Rg.Sw.Glob.DCalcEH.crd_cont
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:28:18.441418+00:00
-- url     : https://prove2.me/submissions/43ae48ac-1dd1-48ce-ba5e-2e4ccf3ec13d

import Mathlib
import Definitions.hex_3c.hex_1d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DCalcD
import Definitions.hex_f4.hex_18.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DCalcE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
open PositivityTheory.Rg.Sw.Glob.DCalcEH
open DCalcH DCalcBH DCalcDH
variable {m n : ℕ}
theorem solution (X : Fin n → ℝ) (s : ℝ) : Continuous fun u : Fin m → Fin n → ℂ => crd (vS u X s) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold crd; first | fun_prop | continuity | measurability | simp_all | aesop)
