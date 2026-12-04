-- Prove2me | solution 1 for P2M_GlobalTheory_RealLift_VacBox_sub_smul__690aefccfcf9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:32:18.179407+00:00
-- url     : https://prove2.me/submissions/b46ed7fd-7559-4854-a095-7bc95c8a0a17

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_17.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DblCol
import Definitions.hex_68.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasArchDerivativeOnPureTensorUniqueAdelicOperato
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_06.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledHermitianSpaceFrameOfFrameStatement
import Definitions.hex_a0.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodConstantPolynomialsNeZeroStatement
import Definitions.hex_eb.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergDerivativeOnSchwartzTensorConjStatement
import Definitions.hex_ee.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHeisenbergOperatorOfCoordsRealISmulSignConjOStatement
import Definitions.hex_b5.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledSpaceFrameColBlocksEqStatement
import Definitions.hex_f2.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledFockVacuumEqSmulVacuumMulConj
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.RealLift.Dbl
noncomputable section
open GlobalTheory GlobalTheory.RealLift GlobalTheory.RealLift.VacBox
namespace GlobalTheory.RealLift.VacBox
theorem _root_.solution {m n k : Type} (z : ℂ) (M : Matrix m n ℂ) (e : k → n) :
    (z • M).submatrix id e = z • M.submatrix id e := rfl
end GlobalTheory.RealLift.VacBox
