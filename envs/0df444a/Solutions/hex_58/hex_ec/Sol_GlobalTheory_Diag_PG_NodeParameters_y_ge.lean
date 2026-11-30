-- Prove2me | solution 1 for GlobalTheory.Diag.PG.NodeParameters.y_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:34:31.508823+00:00
-- url     : https://prove2.me/submissions/d1162b63-8d92-4408-9676-6ea82908aac0

import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_b8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ToGlob0
import Definitions.hex_91.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NodesOfSizeData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Diag.PG
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.NodeParameters
namespace GlobalTheory.Diag.PG.NodeParameters
theorem _root_.solution {eps x : ℝ} (he : 0 < eps) (hx : (4 + 18 / eps) ^ (3 / eps) ≤ x) :
    4 + 18 / eps ≤ x ^ (eps / 3) := by
  have h0 : 0 ≤ 4 + 18 / eps := by positivity
  calc 4 + 18 / eps = ((4 + 18 / eps) ^ (3 / eps)) ^ (eps / 3) := by
        rw [← Real.rpow_mul h0]
        have : 3 / eps * (eps / 3) = 1 := by field_simp
        rw [this, Real.rpow_one]
    _ ≤ x ^ (eps / 3) := Real.rpow_le_rpow (by positivity) hx (by positivity)
end GlobalTheory.Diag.PG.NodeParameters
