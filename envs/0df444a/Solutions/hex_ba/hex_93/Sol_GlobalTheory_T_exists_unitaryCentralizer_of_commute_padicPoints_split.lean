-- Prove2me | solution 1 for GlobalTheory.T.exists_unitaryCentralizer_of_commute_padicPoints_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:45:06.438487+00:00
-- url     : https://prove2.me/submissions/fc44a131-3d58-41da-a2dc-e493a229b78a

import Mathlib
import Definitions.hex_89.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryCentralizerOfCommutePadicPointsSpli
import Mathlib
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupToPadicPointsDegreeOneEqUnitaryPoints
import Definitions.hex_1d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryCentralizerOfCommutePadicPointsSpliStatement
import Theorems.hex_14.hex_e5.Thm_GlobalTheory_TorCls_centraliser_at_p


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
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (β : G.Cˣ), sh G β = β → ∀ (y₀ : grp G β) (c : Gr G 1), c * toP1 G β y₀ = toP1 G β y₀ * c → ∃ z : (ℚ_[p] ⊗[ℚ] G.C)ˣ × ℚ_[p]ˣ, InT G ℚ_[p] β (((y₀ : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C) z ∧ psiP G z = c := by
  first | exact @GlobalTheory.TorCls.centraliser_at_p | exact GlobalTheory.TorCls.centraliser_at_p | (intros; apply GlobalTheory.TorCls.centraliser_at_p <;> assumption)
end _root_.GlobalTheory.T
