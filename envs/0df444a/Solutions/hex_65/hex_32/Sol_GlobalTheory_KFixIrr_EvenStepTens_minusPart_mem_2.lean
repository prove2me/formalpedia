-- Prove2me | solution 2 for GlobalTheory.KFixIrr.EvenStepTens.minusPart_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:18:55.347878+00:00
-- url     : https://prove2.me/submissions/5c078a56-3d97-4bf2-be6d-5da2d91ce5f7

import Mathlib
import Definitions.hex_8f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemDegLE
import Definitions.hex_a6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterPartTensorSpan
import Definitions.hex_c8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionHomogeneousEigenvectorStatement
import Definitions.hex_3f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineMatrixKroneckerLeftFactorEqZeroOfIsPC
import Definitions.hex_51.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFixedDegreeFiltrationStepUp
import Theorems.hex_9e.hex_64.Thm_GlobalTheory_FockDeg_downOp_mem
import Theorems.hex_c8.hex_84.Thm_GlobalTheory_FockDeg_fockAct2_eq
import Theorems.hex_b6.hex_5a.Thm_GlobalTheory_FockDeg_lineMatrixKroneckerRightFactor_eq_zero_of_isPC
import Theorems.hex_58.hex_13.Thm_GlobalTheory_FockDeg_minusPart_omAct
import Theorems.hex_5d.hex_98.Thm_GlobalTheory_JointHarm_fockAct2_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.RealLift MvPolynomial
open GlobalTheory GlobalTheory.KFixIrr GlobalTheory.KFixIrr.EvenStepTens
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q R S : ℕ}
namespace GlobalTheory.KFixIrr.EvenStepTens
theorem _root_.solution (Z : Mat R S) (hZ : IsPC Z) (k : ℕ) (g : Formalism.BasicNotions.TH.Pol P Q R S)
    (hg : g ∈ homog (Ln P Q R S) k) : minusPart (fockAct2 P Q R S Z) g ∈ homog (Ln P Q R S) (k - 2) := by
  rw [GlobalTheory.FockDeg.fockAct2_eq, GlobalTheory.FockDeg.minusPart_omAct (GlobalTheory.FockDeg.lineMatrixKroneckerRightFactor_eq_zero_of_isPC hZ)]
  exact GlobalTheory.FockDeg.downOp_mem _ k g hg
end GlobalTheory.KFixIrr.EvenStepTens
