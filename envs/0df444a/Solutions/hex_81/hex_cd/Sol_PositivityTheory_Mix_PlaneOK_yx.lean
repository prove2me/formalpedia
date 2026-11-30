-- Prove2me | solution 1 for PositivityTheory.Mix.PlaneOK.yx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-24T12:00:11.678443+00:00
-- url     : https://prove2.me/submissions/88d29e02-706b-48fc-9316-219c493e16c7

import Mathlib
import Definitions.hex_fd.hex_c3.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_PlaneGen
import Theorems.hex_e3.hex_41.Thm_PositivityTheory_Mix_PlaneOK_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Mix
open Matrix
variable {R : Type} [CommRing R] {n k : ℕ}
variable {c : R →+* R} {J : Matrix (Fin n) (Fin n) R}
open PositivityTheory.Mix.PlaneOK
variable {ε : R} {x y : Fin n → R} {ι : Matrix (Fin n) (Fin k) R} (h : PlaneOK c J ε x y ι)
include h
namespace PositivityTheory.Mix.PlaneOK
theorem _root_.solution : bf c J y x = ε := by rw [h.symm, h.xy, map_one, mul_one]
end PositivityTheory.Mix.PlaneOK
