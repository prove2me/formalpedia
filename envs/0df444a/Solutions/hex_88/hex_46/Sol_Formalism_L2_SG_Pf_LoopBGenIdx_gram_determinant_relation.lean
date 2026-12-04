-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LoopBGenIdx.gram_determinant_relation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:38:08.19832+00:00
-- url     : https://prove2.me/submissions/0ba1f32e-0a93-4e76-a11c-08deee637e26

import Mathlib
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_c4.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvertibleIdealIndex_SubmodulePiToAddSubgroup
import Definitions.hex_31.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_GramDeterminantOfGenericIndex
import Definitions.hex_b8.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopBGenIdx
import Theorems.hex_9d.hex_64.Thm_Formalism_L2_SG_Pf_LoopBGenIdx_genIdxPseudo_holds
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_2f.hex_f7.Thm_Formalism_L2_SG_DetUU_gram_determinant_of_generic_index


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical nonZeroDivisors Pointwise
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LoopBGenIdx
open Formalism.MainNotions.S Formalism.L2.SG.DetUU
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.LoopBGenIdx
theorem _root_.solution : Formalism.L2.SG.LoopsFinal.GramDeterminantCount := gram_determinant_of_generic_index genIdxPseudo_holds
end Formalism.L2.SG.Pf.LoopBGenIdx
