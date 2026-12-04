-- Prove2me | solution 1 for GlobalTheory.NoFixOne.Yv_trace
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:28:20.997942+00:00
-- url     : https://prove2.me/submissions/59574224-269a-4b25-b46c-ccf42545d205

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_73.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.NoFixOne
open MvPolynomial Formalism.BasicNotions.TH
variable {P Q R S : ℕ}
theorem solution (v u : Fin Q → ℂ) : (Yv (P := P) v u).trace = ∑ a, v a * u a := by
  simp [Yv, Matrix.trace, Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.vecMulVec_apply]
