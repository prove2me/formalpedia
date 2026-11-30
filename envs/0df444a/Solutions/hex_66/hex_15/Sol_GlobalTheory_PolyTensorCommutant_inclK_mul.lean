-- Prove2me | solution 1 for GlobalTheory.PolyTensorCommutant.inclK_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:24:55.26528+00:00
-- url     : https://prove2.me/submissions/5b9c3d82-1fc8-40b6-ac79-f7fcdb76a863

import Mathlib
import Definitions.hex_eb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolySubComm
import Definitions.hex_cc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixEqAevalOfCommute
import Definitions.hex_0b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMatrixAdjoinTensorUnramifiedOfCommuteSepar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.LKRes GlobalTheory.LKMid
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PolyTensorCommutant
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (r : ℕ)
attribute [local instance] algK
namespace GlobalTheory.PolyTensorCommutant
theorem _root_.solution (a : K) (x : KQ p K r) : inclK p K r a * x = a • x := by
  rw [Algebra.smul_def]; rfl
end GlobalTheory.PolyTensorCommutant
