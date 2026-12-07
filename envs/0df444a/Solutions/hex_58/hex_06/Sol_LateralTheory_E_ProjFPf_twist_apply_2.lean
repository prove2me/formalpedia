-- Prove2me | solution 2 for LateralTheory.E.ProjFPf.twist_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:01:52.294576+00:00
-- url     : https://prove2.me/submissions/e9427e2a-b4d1-4129-ae3d-5d1c37d691b3

import Definitions.hex_ba.hex_34.Def_Development_EtaleCohomology_EtaleSheaves_TorEtPf
import Definitions.hex_d4.hex_99.Def_Development_EtaleCohomology_EtaleSheaves_ProjFPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.t_E1Cut LateralTheory.E.LCSplitPf LateralTheory.E.TorEtPf
open LateralTheory LateralTheory.E LateralTheory.E.ProjFPf
variable {q : ℕ} [NeZero q] {A : Type} [CommRing A] {ε : ZMod q → A}
theorem solution (hε : CompleteOrthogonalIdempotents ε) (z : ZMod q → A) (k : ZMod q) :
    twist hε z k = ∑ c, ε c * z (k + c) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
