-- Prove2me | solution 1 for GlobalTheory.NormalCore.apow_half_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:18:30.429586+00:00
-- url     : https://prove2.me/submissions/4fbf59e2-907a-4348-a43e-05c7b639a615

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemTwistSpan
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_43.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankBilinearInvariantScalingStatement
import Definitions.hex_ba.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalValueFirstClopenPartitionStatement
import Definitions.hex_32.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalValueSecondClopenPartitionStatement
import Definitions.hex_e1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RefinedBoxDisjointCoverStatement
import Definitions.hex_da.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EboxIsClopenStatement
import Definitions.hex_f1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalUniformizerBoxTransformStatement
import Definitions.hex_31.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalUnitBoxInvariantStatement
import Definitions.hex_a0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialCharacterUniformizerOrUnitStatement
import Definitions.hex_f4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentBoxMovedByGlStatement
import Definitions.hex_f8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRowSectionExistsStatement
import Definitions.hex_5f.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRightInverseExistsStatement
import Definitions.hex_53.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralGlBoxTransformStatement
import Definitions.hex_e9.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantBilinearNontrivialCharacter
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_dd.hex_80.Thm_GlobalTheory_SplitWeil_Model_nabs_pos
import Theorems.hex_b1.hex_39.Thm_GlobalTheory_SplitWeil_nabs_pos
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormalCore
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.NormalCore
theorem _root_.solution (x : kˣ) (d : ℕ) : ∃ a : ℝ, 0 < a ∧ apow x ((d : ℂ) / 2) = a := by
  refine ⟨(GlobalTheory.SplitWeil.nabs k x) ^ ((d : ℝ) / 2), Real.rpow_pos_of_pos (GlobalTheory.SplitWeil.Model.nabs_pos x) _, ?_⟩
  rw [apow, Complex.ofReal_cpow (GlobalTheory.SplitWeil.Model.nabs_pos x).le]
  push_cast; rfl
end GlobalTheory.NormalCore
