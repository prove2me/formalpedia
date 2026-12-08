-- Prove2me | solution 3 for GlobalTheory.TorCls.AtP.localization_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:35:54.669072+00:00
-- url     : https://prove2.me/submissions/7dc3b8d0-ceb5-4e94-be9c-f9326d40d64d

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold G.C; first | rfl | ring | abel | norm_num | simp_all | grind)
