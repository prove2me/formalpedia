-- Prove2me | solution 2 for PositivityTheory.Rg.Sw.Glob.DenseP.mR_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:13:45.700844+00:00
-- url     : https://prove2.me/submissions/b00c6dcd-c441-4aa9-a4c0-4a3cfa032c1d

import Definitions.hex_80.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DenseD
import Definitions.hex_88.hex_80.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DenseA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.DenseP
variable {n : ℕ}
theorem solution (x y : GR n) : mR (x * y) = mR x * mR y := by 
  first | rfl | exact map_mul _ _ _
