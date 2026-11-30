-- Prove2me | solution 1 for GlobalTheory.FockDegreeFine.arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:04:15.285045+00:00
-- url     : https://prove2.me/submissions/b9049ca5-08fc-4970-bbca-42986418293b

import Mathlib
import Definitions.hex_1e.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelLossDegreeBounds
import Definitions.hex_01.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeGapBound
import Definitions.hex_36.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHeightOneIdealIffAdditiveValuationPos
import Definitions.hex_a6.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NuAbsPlaceFine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.G NumberField GlobalTheory.IndefiniteRowSideFullHecke.LevelLossDegreeBounds
open GlobalTheory GlobalTheory.FockDegreeFine
open Classical GlobalTheory.FockDegreeGap
variable {D : D7} {L : SizeData₂ D}
namespace GlobalTheory.FockDegreeFine
theorem _root_.solution (k m t N S η : ℝ) (hm : 1 ≤ m) (hk : 1 ≤ k) (hkm : k + m ≤ N) (ht : 1 ≤ t) (hS : 0 ≤ S) (hη : 0 ≤ η) :
    k * (S + N) + m * (t + 1) * (2 * η) + (4 * S + 2 * N + 1 + η) + (k * (S + 2 * N) + 2 * m * (η + 2 * N)) ≤
      20 * (k * S + N ^ 2 + m * t * η) := by
  have h1 : S ≤ k * S := le_mul_of_one_le_left hS hk
  have h2 : k * N ≤ N * N := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h3 : m * N ≤ N * N := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h4 : N ≤ N * N := le_mul_of_one_le_left (by linarith) (by linarith)
  have h5 : η ≤ m * η := le_mul_of_one_le_left hη hm
  have h6 : m * η ≤ t * (m * η) := le_mul_of_one_le_left (by linarith) ht
  nlinarith
end GlobalTheory.FockDegreeFine
