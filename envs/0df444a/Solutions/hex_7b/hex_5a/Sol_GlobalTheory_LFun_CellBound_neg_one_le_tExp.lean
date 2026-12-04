-- Prove2me | solution 1 for GlobalTheory.LFun.CellBound.neg_one_le_tExp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T19:48:06.509541+00:00
-- url     : https://prove2.me/submissions/1fc71896-133f-4805-8485-423898fa1b1f

import Mathlib
import Definitions.hex_63.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeVecMemFixed
import Definitions.hex_5e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiJFrame
import Definitions.hex_c9.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryIwasawaCellBoundSmallTorusDoubleCoset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.InertThetaCompare
open GlobalTheory GlobalTheory.LFun GlobalTheory.LFun.CellBound
namespace GlobalTheory.LFun.CellBound
theorem _root_.solution {n : ℕ} {a : Fin (n / 2) → ℤ} (h : ∀ i, |a i| ≤ 1) (j : Fin n) :
    -1 ≤ tExp n (n / 2) a j := by
  unfold tExp
  split_ifs with h1 h2
  · exact (abs_le.mp (h _)).1
  · have := (abs_le.mp (h ⟨n - 1 - j.1, h2.2⟩)).2
    omega
  · norm_num
end GlobalTheory.LFun.CellBound
