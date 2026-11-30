-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.LZ.z0_insOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:33:09.474541+00:00
-- url     : https://prove2.me/submissions/daefd41e-f7db-4e34-86ca-c8478c179692

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_32.hex_51.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_z0_cOp
import Theorems.hex_07.hex_9e.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_z0_mul
import Theorems.hex_ee.hex_1e.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_z0_sum
import Theorems.hex_bd.hex_01.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_insOp_apply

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
variable {X : Type} [AddCommGroup X] [Module ℂ X] {S : Type} [Fintype S] [DecidableEq S]
  {QQ : ℂ → Wd.M2 (Op X)}
namespace Formalism.FourierDecayAlt.P.Dx1.LZ
theorem _root_.solution (a : S) (M : Wd.M2 (Wd.SlopeTestRemainingChoices S (Op X))) (hM : ∀ i j x y, Z0 (M i j x y)) (x y : Wd.Ix S) :
    Z0 (insOp a M x y) := by
  rw [insOp_apply]
  exact z0_sum _ _ fun i _ => z0_sum _ _ fun j _ => z0_sum _ _ fun u _ => z0_mul (z0_cOp _) (hM i j u y)
end Formalism.FourierDecayAlt.P.Dx1.LZ
