-- Prove2me | solution 1 for GlobalTheory.TorCls.AtP.localization_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:27:30.425843+00:00
-- url     : https://prove2.me/submissions/50f29024-4cd5-4c6e-a991-75d8f7795d1f

import Mathlib
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupToPadicPointsDegreeOneEqUnitaryPoints
import Definitions.hex_65.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapQrOneBijective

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
theorem _root_.solution (G : HTGroup p) (g : G.GQp) : G.localization₂ g = phiP G (g : (ℚ_[p] ⊗[ℚ] G.C)ˣ × ℚ_[p]ˣ) := rfl
end GlobalTheory.TorCls.AtP
