-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.LZ.cOp_mul_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:42:06.789315+00:00
-- url     : https://prove2.me/submissions/f6505f0c-435b-43f1-a2a1-876bceee85fe

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_42.hex_15.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_op_ext
import Theorems.hex_fa.hex_1e.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_ap_mul
import Theorems.hex_33.hex_e0.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_ap_zero
import Theorems.hex_03.hex_47.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_ap_cOp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
open scoped ComplexConjugate Matrix
open Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1 Formalism.FourierDecayAlt.P.Dx1.LZ
noncomputable section
variable {X : Type} [AddCommGroup X] [Module ℂ X]
namespace Formalism.FourierDecayAlt.P.Dx1.LZ
theorem _root_.solution (c : ℂ) : D.cOp c * (0 : Op X) = 0 := by
  exact op_ext fun x => by rw [ap_mul, ap_zero, ap_cOp, smul_zero]
end Formalism.FourierDecayAlt.P.Dx1.LZ
