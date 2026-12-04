-- Prove2me | solution 1 for GlobalTheory.BCT.KapMul.aeval_blkGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:29:34.51322+00:00
-- url     : https://prove2.me/submissions/2cea5f60-8103-4d3c-b1d6-ff101e70d669

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_64.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedCentralizerIsNormOneTorus
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_4a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaConstantMulOfCoprimeEllipticPolynomials
import Theorems.hex_c1.hex_24.Thm_GlobalTheory_BCT_KapMul_blkGL_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.KapMul
variable {R : Type} [CommRing R] {n a b : ℕ}
variable (h : Matrix (Fin n) (Fin a ⊕ Fin b) R) (h' : Matrix (Fin a ⊕ Fin b) (Fin n) R) (h1 : h * h' = 1)
    (h2 : h' * h = 1)
namespace GlobalTheory.BCT.KapMul
theorem _root_.solution (x : GL (Fin a) R) (y : GL (Fin b) R) (f : R[X]) :
    aeval (blkGL h h' h1 h2 (x, y)).val f = blkHom h h' h1 h2 (aeval x.val f, aeval y.val f) := by
  rw [blkGL_val, aeval_algHom_apply, aeval_prod_apply]
end GlobalTheory.BCT.KapMul
