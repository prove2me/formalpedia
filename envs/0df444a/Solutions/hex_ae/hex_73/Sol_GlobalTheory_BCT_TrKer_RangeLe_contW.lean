-- Prove2me | solution 1 for GlobalTheory.BCT.TrKer.RangeLe.contW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T13:45:26.324975+00:00
-- url     : https://prove2.me/submissions/8fba75f8-5a4e-46b4-a9dc-9d3df948f477

import Mathlib
import Definitions.hex_98.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSplitFinMulSplitInf
import Definitions.hex_f0.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAutFormUCoef
import Definitions.hex_51.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenProductOfLocalLevelsUnitary
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightEqOfFinitePartNeBot
import Definitions.hex_d7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousMatrixCoeffInfinitePlacesWeightRepStatement
import Definitions.hex_63.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteUnitaryRationalPointSplitFiniteInfiniteStatement
import Definitions.hex_0f.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanRealPointsWeightRepresentationEqTopStatement
import Definitions.hex_81.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedVectorFormValuesMemISupFixedPartsStatement
import Definitions.hex_76.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorFormTensorRangeLeUnitaryAutFormsWeightLeve
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_7c.hex_03.Thm_GlobalTheory_T_continuous_matrixCoeff_infinitePlacesWeightRep
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.BCT.TrKer
open scoped Classical TensorProduct Topology
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.TrKer GlobalTheory.BCT.TrKer.RangeLe
namespace GlobalTheory.BCT.TrKer.RangeLe
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (lam : InfinitePlace E → DomWeight n) (u : Wsp lam) (ℓ : Module.Dual ℂ (Wsp lam)), Continuous fun g : UA E n => ℓ (wInf lam g u) := GlobalTheory.T.continuous_matrixCoeff_infinitePlacesWeightRep
end GlobalTheory.BCT.TrKer.RangeLe
