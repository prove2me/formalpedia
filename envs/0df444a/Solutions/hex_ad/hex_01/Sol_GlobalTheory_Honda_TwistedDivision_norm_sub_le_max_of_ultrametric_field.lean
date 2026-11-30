-- Prove2me | solution 1 for GlobalTheory.Honda.TwistedDivision.norm_sub_le_max_of_ultrametric_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:53:09.242331+00:00
-- url     : https://prove2.me/submissions/a4cd9eb3-1f55-44e9-ae86-426c4aae74fd

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_47.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormSubLeMaxOfUltrametricField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Honda GlobalTheory.Honda.TwistedDivision
variable {K : Type} [NormedField K]
namespace GlobalTheory.Honda.TwistedDivision
theorem _root_.solution [IsUltrametricDist K] (x y : K) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max x (-y)).trans_eq (by rw [norm_neg])
end GlobalTheory.Honda.TwistedDivision
