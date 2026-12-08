-- Prove2me | solution 1 for GlobalTheory.GLParametrix.continuous_lmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T05:42:15.741733+00:00
-- url     : https://prove2.me/submissions/7bb2becf-7238-4406-925a-0ba5376ac51b

import Mathlib
import Definitions.hex_36.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasKOp
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_cc.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlRes
import Definitions.hex_14.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsExpLieAlgebraComplexUnits
import Definitions.hex_73.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothConvolutionEqDerivativeStatement
import Definitions.hex_ed.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaplacianPolynomialKernelOfPolynomialLaplacianStatement
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarGLRealPointsDensityDetInvStatement
import Definitions.hex_5a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTestFunctionLieAlgebraPullbackDetStatement
import Definitions.hex_7b.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTestFunctionReproducingLaplacianPolySoluti
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.HCF GlobalTheory.CuspQuot GlobalTheory.HCAlpha MeasureTheory
open scoped ContDiff
open GlobalTheory GlobalTheory.GLParametrix
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace GlobalTheory.GLParametrix
theorem _root_.solution : Continuous fun x : Lie E a => lmul x := by
  let L : Lie E a →ₗ[ℝ] (Lie E a →L[ℝ] Lie E a) :=
    { toFun := lmul
      map_add' := fun x y => ContinuousLinearMap.ext fun z =>
        (Matrix.add_mul (Matrix.of x) (Matrix.of y) (Matrix.of z) : _)
      map_smul' := fun c x => ContinuousLinearMap.ext fun z =>
        (Matrix.smul_mul c (Matrix.of x) (Matrix.of z) : _) }
  exact L.continuous_of_finiteDimensional
end GlobalTheory.GLParametrix
