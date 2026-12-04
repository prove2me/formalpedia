-- Prove2me | solution 1 for Formalism.L2.NChoiceTied.conjAllAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:21:48.655271+00:00
-- url     : https://prove2.me/submissions/a95b4f67-1ef7-4520-b587-dc294e900da1

import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
import Definitions.hex_5c.hex_cb.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsGoodPlacesEveryConjugate
import Definitions.hex_b1.hex_91.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_Choice
import Theorems.hex_eb.hex_d2.Thm_Formalism_L2_raw_pow_of_pack
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_b2.hex_9c.Thm_Formalism_MainNotions_TwGoodAll_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open Formalism Formalism.L2
variable {D : D7} {C : NChoice D} {I : TwIn D} {Av : TwAv D}
namespace Formalism.L2
namespace NChoiceTied
theorem _root_.solution (hT : NChoiceTied D C I Av) : TwConjAllAt D C := by
  unfold TwConjAllAt
  intro w w' hw hw' h
  obtain ⟨a, ha, hp⟩ := hT.one w w' hw hw' h
  unfold NChoicePack twPack twPackPow at hp
  refine ⟨if C.sd w = C.sd w' then a else -a, ?_, ?_⟩
  · split_ifs
    · exact ha
    · rwa [Int.natAbs_neg]
  · exact raw_pow_of_pack hp
end NChoiceTied
end Formalism.L2
