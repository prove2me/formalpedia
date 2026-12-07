-- Prove2me | solution 2 for PositivityTheory.Sph.M2.GenA.tv_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:58:50.071744+00:00
-- url     : https://prove2.me/submissions/9b71a93d-536b-4b2a-a43c-87dd63f16830

import Mathlib
import Definitions.hex_94.hex_cb.Def_Development_WeilBound_ThetaLifts_SphericalLattices_DgPerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph PositivityTheory.Sph.M2 PositivityTheory.Sph.M2.GenA
open Matrix
variable {K : Type} [Field K] {n : Type} [Fintype n] [DecidableEq n]
theorem solution {i j : n} (h : i ≠ j) (s : K) : ((tv h s : GL n K) : Matrix n n K) = transvection i j s := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
