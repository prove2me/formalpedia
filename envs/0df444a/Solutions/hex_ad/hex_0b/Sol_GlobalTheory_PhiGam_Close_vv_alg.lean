-- Prove2me | solution 1 for GlobalTheory.PhiGam.Close.vv_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:10:50.429114+00:00
-- url     : https://prove2.me/submissions/141e202b-de25-4a07-b631-2b5845dc17b2

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_00.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CloseVectorNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Close
variable {k : Type} [Field k]
namespace GlobalTheory.PhiGam.Close
theorem _root_.solution : vv k = algebraMap k⟦X⟧ k⸨X⸩ PowerSeries.X := by
  simp [vv]
end GlobalTheory.PhiGam.Close
