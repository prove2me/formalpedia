-- Prove2me | solution 1 for GlobalTheory.JSW.CauchyGlue.alternant_eq_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:29:16.905045+00:00
-- url     : https://prove2.me/submissions/1b0dbbea-a09f-47de-b712-18b4d9606184

import Mathlib
import Definitions.hex_07.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurEqJtDet
import Definitions.hex_44.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurMulDetEqDet
import Definitions.hex_ec.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacobiTrudiAlternantExpansionStatement
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurPolynomialPadZerosEqJacobiTrudiDeterminantStatement
import Definitions.hex_ba.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CauchyIdentitySchurFormalDegree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.CauchyGlue
namespace GlobalTheory.JSW.CauchyGlue
theorem _root_.solution (A : Type*) [CommRing A] (m : ℕ) (μ : Fin m → ℕ) :
    alternant A m μ = Matrix.det (Matrix.of fun i j : Fin m => (X i : MvPolynomial (Fin m) A) ^ μ j) := by
  rw [alternant, ← Matrix.det_transpose]
  rfl
end GlobalTheory.JSW.CauchyGlue
