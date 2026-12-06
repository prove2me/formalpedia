-- Prove2me | solution 2 for Formalism.L2.KerInert.basisInv_of_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T22:26:30.598185+00:00
-- url     : https://prove2.me/submissions/53b089cd-9591-493e-9d0e-fb6ca7a81b15

import Definitions.hex_4c.hex_6c.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMInv
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Definitions.hex_74.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_OkpDict
import Definitions.hex_f5.hex_d1.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_UnitSubstOfLoc
import Theorems.hex_9f.hex_bb.Thm_Formalism_L2_KerInert_unitSubst_of_loc
import Theorems.hex_6e.hex_41.Thm_Formalism_L2_KerInert_basisInv_of_unitSubst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
namespace Formalism.L2.KerInert
theorem _root_.solution (hU : UnitSubstLoc) : BasisInv := basisInv_of_unitSubst (unitSubst_of_loc hU)
end Formalism.L2.KerInert
