-- Prove2me | solution 1 for GlobalTheory.FinalJoin2.exists_window_start
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T22:24:36.693381+00:00
-- url     : https://prove2.me/submissions/2ed9e276-cccb-40a1-8b7c-3b615174b730

import Mathlib
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_80.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_JointQ
import Definitions.hex_d4.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SetUnipotentTranslate
import Definitions.hex_4d.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AuxiliaryPrimeCoprimeSmallConductor
import Definitions.hex_7d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsExplicitParameters
import Definitions.hex_4d.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLevChOfLevelPrime
import Definitions.hex_1c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HostExOfPublished
import Definitions.hex_8a.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormPrimesAndLevelPrime
import Definitions.hex_58.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SmallPrimeOneOfTzRat
import Definitions.hex_76.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowNumAt
import Definitions.hex_b2.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsStdLarge
import Definitions.hex_55.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeZBaseOfPowLeN
import Definitions.hex_ac.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsBaseOfRich
import Definitions.hex_fe.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_JointQOfSmallField
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HostSzOfSizes
import Definitions.hex_32.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIsRayIntermediateField
import Definitions.hex_ed.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ErrorDataOfNormGeneratorsStatement
import Definitions.hex_6c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsStagesWithDeltaStatement
import Definitions.hex_c1.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardFrameOfDiagonalStages
import Definitions.hex_5b.hex_58.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsRecordOverChoices
import Theorems.hex_0e.hex_d4.Thm_GlobalTheory_IsAnalyticGroupChart_log_exp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinalJoin2
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX NumberField
open GlobalTheory.FieldSize GlobalTheory.FinalJoin GlobalTheory.FinalJoin2 Formalism.L2.Pj Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons GlobalTheory.RunJoin
open GlobalTheory.Mem
open GlobalTheory.EX.OB
namespace GlobalTheory.FinalJoin2
theorem _root_.solution (N y G : ℝ) (hN : 0 < N) (hG : 0 < G) : ∃ Ds : ℝ, 0 < Ds ∧
    y ≤ Real.log ((Ds / ((1 : ℕ) : ℝ)) ^ ((1 : ℝ) / N) * G ^ (-(2 : ℝ) / N)) := by
  refine ⟨Real.exp (N * y + 2 * Real.log G), Real.exp_pos _, le_of_eq ?_⟩
  rw [Nat.cast_one, div_one, ← Real.exp_mul, Real.rpow_def_of_pos hG, ← Real.exp_add, Real.log_exp]
  field_simp
  ring
end GlobalTheory.FinalJoin2
