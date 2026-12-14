-- Prove2me | solution 2 for PositivityTheory.Rg.Sw.Glob.Vac.cont_nbar
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:45:27.001541+00:00
-- url     : https://prove2.me/submissions/2cd18e19-810e-489d-9069-7fee9e52eb19

import Mathlib
import Definitions.hex_86.hex_8f.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocVacB
import Definitions.hex_4e.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocVacC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology Polynomial
open scoped ComplexConjugate
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.Vac
variable {n : ℕ}
theorem solution : Continuous (nbar (n := n)) := by
  try intros
  first | fun_prop | continuity | measurability | simp | simp_all
