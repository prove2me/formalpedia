-- Prove2me | solution 2 for GlobalTheory.TypeSum.CasBasis.star_invSqrtTwo_mul_I
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:47:21.272323+00:00
-- url     : https://prove2.me/submissions/6d1223e6-1c25-49d4-85ed-a3893f810916

import Mathlib
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InnerDRepSq
import Definitions.hex_55.hex_38.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OrthonormalBasesMemUnitaryLieAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis
variable {n : ℕ} {ε : Fin n → Bool}
theorem solution : star (invSqrtTwo * Complex.I) = -(invSqrtTwo * Complex.I) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
