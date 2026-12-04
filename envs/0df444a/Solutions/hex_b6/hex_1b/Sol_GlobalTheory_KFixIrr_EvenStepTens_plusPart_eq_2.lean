-- Prove2me | solution 2 for GlobalTheory.KFixIrr.EvenStepTens.plusPart_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:18:58.499171+00:00
-- url     : https://prove2.me/submissions/04208f1c-410f-44ea-b1aa-a659287bd52a

import Mathlib
import Definitions.hex_8f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemDegLE
import Definitions.hex_a6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterPartTensorSpan
import Definitions.hex_c8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionHomogeneousEigenvectorStatement
import Definitions.hex_3f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineMatrixKroneckerLeftFactorEqZeroOfIsPC
import Definitions.hex_51.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFixedDegreeFiltrationStepUp
import Theorems.hex_c8.hex_84.Thm_GlobalTheory_FockDeg_fockAct2_eq
import Theorems.hex_b6.hex_5a.Thm_GlobalTheory_FockDeg_lineMatrixKroneckerRightFactor_eq_zero_of_isPC
import Theorems.hex_b8.hex_3a.Thm_GlobalTheory_FockDeg_omAct_eq_parts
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
theorem _root_.solution (Z : Mat R S) (hZ : IsPC Z) (g : Formalism.BasicNotions.TH.Pol P Q R S) :
    plusPart (fockAct2 P Q R S Z) g = fockAct2 P Q R S Z g - minusPart (fockAct2 P Q R S Z) g := by
  rw [eq_sub_iff_add_eq, GlobalTheory.FockDeg.fockAct2_eq]
  exact (GlobalTheory.FockDeg.omAct_eq_parts (GlobalTheory.FockDeg.lineMatrixKroneckerRightFactor_eq_zero_of_isPC hZ) g).symm
end GlobalTheory.KFixIrr.EvenStepTens
