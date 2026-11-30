-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.LZ.free_insOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:52:03.780071+00:00
-- url     : https://prove2.me/submissions/16881014-fb30-4c83-9075-4bb4db4e00b2

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_11.hex_5a.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_cOp_zero_mul
import Theorems.hex_8b.hex_a4.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_cOp_mul_zero
import Theorems.hex_c9.hex_39.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_eU_apply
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
theorem _root_.solution {a b : S} (hab : a ≠ b) (M : Wd.M2 (Wd.SlopeTestRemainingChoices S (Op X))) (hM : ∀ i j, Free a (M i j)) :
    Free a (insOp b M) := by
  intro x y hxy
  rw [insOp_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun u _ => ?_
  by_cases hu : x a = u a
  · rw [hM i j u y (by rwa [← hu]), cOp_mul_zero]
  · rw [eU_apply, if_neg (fun h => hu (h.2.2 a hab)), cOp_zero_mul]
end Formalism.FourierDecayAlt.P.Dx1.LZ
