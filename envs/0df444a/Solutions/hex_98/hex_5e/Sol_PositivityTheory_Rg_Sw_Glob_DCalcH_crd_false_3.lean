-- Prove2me | solution 3 for PositivityTheory.Rg.Sw.Glob.DCalcH.crd_false
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:38:44.241001+00:00
-- url     : https://prove2.me/submissions/d7adc3fe-af18-416f-b7ce-191955b8bd7e

import Definitions.hex_d9.hex_30.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DifferenceQuotientIsometryExchangeAlt
import Definitions.hex_05.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DCalcA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
open PositivityTheory.Rg.Sw.Glob.DCalcH
variable {m n : ℕ}
theorem solution (v : Fin m → Fin n → ℂ) (a : Fin m) (j : Fin n) : crd v (a, j, false) = v a j := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
