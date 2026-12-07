-- Prove2me | solution 2 for GlobalTheory.LeviFubini.int_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:22:38.861504+00:00
-- url     : https://prove2.me/submissions/5054ecbd-0194-4575-91b6-1473e7133dbb

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_66.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UNInjective
import Definitions.hex_1f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevOpMemFixed
import Definitions.hex_32.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportTwistedConstantTermSplitPlace
import Definitions.hex_81.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumParabolicQuotientFubini
import Definitions.hex_5f.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusHalfLeviAbsDetStatement
import Definitions.hex_01.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarIntegralNormalizedOpenCompactEqFiniteLevelSuStatement
import Definitions.hex_b9.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviProjectionMaximalCompact
import Definitions.hex_c3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusLeviMaximalCompactOneStatement
import Definitions.hex_0c.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfIsCompactIsOpen
import Definitions.hex_55.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenCompactIntegralMatrixAddSubgroup
import Definitions.hex_92.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarIntegralNormalizedIntegralMatricesTwoSidedMu
import Definitions.hex_cd.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactParabolicUnipotentEqStatement
import Definitions.hex_32.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevOpParabEqLevOpCt
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_73.hex_9a.Thm_GlobalTheory_T_maximal_compact_parabolic_unipotent_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.LeviFubini
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.LeviFubini
theorem _root_.solution {a b n : ℕ} (h : a + b = n) (w : Pl E) :
    ((GlobalTheory.LFun.KGL w n).subgroupOf (parB h w)).comap (uN h w) = intMat a b w ∧
      ((GlobalTheory.LFun.KGL w a).prod (GlobalTheory.LFun.KGL w b)).map (sM h w) ≤ (GlobalTheory.LFun.KGL w n).subgroupOf (parB h w) :=
  GlobalTheory.T.maximal_compact_parabolic_unipotent_eq E a b n h w
end GlobalTheory.LeviFubini
