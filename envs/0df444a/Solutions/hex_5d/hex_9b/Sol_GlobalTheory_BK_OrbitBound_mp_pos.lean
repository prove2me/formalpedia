-- Prove2me | solution 1 for GlobalTheory.BK.OrbitBound.mp_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:37:37.095102+00:00
-- url     : https://prove2.me/submissions/ceb92dd4-05f5-46cf-82cb-0602f85e5537

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_09.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaxFrobeniusOrbitLengthDiffBoundsZmod
import Theorems.hex_f2.hex_bc.Thm_GlobalTheory_BK_OrbitBound_iter_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK Function Finset
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.OrbitBound
variable {e : ℕ} (u : ZMod e)
variable {a : ℕ} (ha : 0 < a) (hu : u ^ a = 1)
include ha hu
namespace GlobalTheory.BK.OrbitBound
theorem _root_.solution (x : ZMod e) : 0 < minimalPeriod (fun y => u * y) x :=
  IsPeriodicPt.minimalPeriod_pos ha (by
    change (fun y => u * y)^[a] x = x
    rw [iter_mul, hu, one_mul])
end GlobalTheory.BK.OrbitBound
