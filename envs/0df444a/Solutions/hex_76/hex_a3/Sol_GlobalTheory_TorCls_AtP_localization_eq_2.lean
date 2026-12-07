-- Prove2me | solution 2 for GlobalTheory.TorCls.AtP.localization_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:09:34.481548+00:00
-- url     : https://prove2.me/submissions/4c9de98b-c1e1-487d-9ca0-e15d228bd5e6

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
theorem solution (G : HTGroup p) (g : G.GQp) : G.localization₂ g = phiP G (g : (ℚ_[p] ⊗[ℚ] G.C)ˣ × ℚ_[p]ˣ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
