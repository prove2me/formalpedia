-- Prove2me | solution 1 for GlobalTheory.TorCls.AtP.qr_one_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:27:44.125597+00:00
-- url     : https://prove2.me/submissions/421df548-3c95-4e31-99dc-e400fbeebb50

import Mathlib
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupToPadicPointsDegreeOneEqUnitaryPoints
import Definitions.hex_65.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapQrOneBijective
import Theorems.hex_17.hex_59.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_finrank_Kn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.TorCls
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.TorCls GlobalTheory.TorCls.AtP
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.TorCls.AtP
theorem _root_.solution : Qr p 1 = ⊥ := by
  have h := ReciprocityTheory.DiscreteGroups.LocalClassField.finrank_Kn p (Q0 p) (by infer_instance) one_pos
  rw [IntermediateField.finrank_bot, one_mul] at h
  exact IntermediateField.finrank_eq_one_iff.1 h
end GlobalTheory.TorCls.AtP
