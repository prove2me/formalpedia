-- Prove2me | solution 1 for GlobalTheory.GLHaar.dL_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T01:59:41.037513+00:00
-- url     : https://prove2.me/submissions/3d19d535-7019-4ecb-83ef-9ee493950f52

import Definitions.hex_cc.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlRes
import Definitions.hex_14.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsExpLieAlgebraComplexUnits
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarGLRealPointsDensityDetInv
import Theorems.hex_18.hex_19.Thm_GlobalTheory_GLHaar_lmul_lmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.HCA GroundTheory.Automorphic
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.GLHaar
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace GlobalTheory.GLHaar
theorem _root_.solution (y x : Lie E a) : dL (lmul y x) = dL y * dL x := by
  unfold dL
  rw [lmul_lmul]
  exact LinearMap.det_comp (lmul y : Lie E a →ₗ[ℝ] Lie E a) (lmul x : Lie E a →ₗ[ℝ] Lie E a)
end GlobalTheory.GLHaar
