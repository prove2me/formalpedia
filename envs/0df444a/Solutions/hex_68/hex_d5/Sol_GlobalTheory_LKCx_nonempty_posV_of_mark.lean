-- Prove2me | solution 1 for GlobalTheory.LKCx.nonempty_posV_of_mark
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:08:07.472568+00:00
-- url     : https://prove2.me/submissions/13f28c92-e9d6-4a44-adf9-efff78ff6ed2

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKCx
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.LKCx
theorem _root_.solution {G : HTGroup p} (P : Pair G) (μ : ℂ) (h : P.Mark μ) :
    ∃ v, sigPosH (G.gram_herm v) = 1 ∧ Nonempty (PosV G v P.β) := by
  obtain ⟨v, hv, x, -, hx⟩ := h
  exact ⟨v, hv, ⟨⟨x, hx⟩⟩⟩
end GlobalTheory.LKCx
