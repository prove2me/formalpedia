-- Prove2me | solution 1 for GlobalTheory.TorsionGerm.nab10_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T19:31:57.613358+00:00
-- url     : https://prove2.me/submissions/7c170ab3-1e05-4ab3-9652-e0549dd2922a

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_9c.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsionFormCongrOfEventuallyEq
import Theorems.hex_e7.hex_89.Thm_GlobalTheory_TorsionGerm_d10_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory.TorsionForm
open GlobalTheory GlobalTheory.TorsionGerm
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
  {τ τ' : E → Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.TorsionGerm
theorem _root_.solution (h : Pt E g → ℝ) {s s' : Pt E g → Ext (n + n + g)} {P : Pt E g}
    (hs : s =ᶠ[𝓝 P] s') (v : Pt E g) : pointDifference h s P v = pointDifference h s' P v := by
  unfold pointDifference; rw [d10_congr hs, hs.eq_of_nhds]
end GlobalTheory.TorsionGerm
