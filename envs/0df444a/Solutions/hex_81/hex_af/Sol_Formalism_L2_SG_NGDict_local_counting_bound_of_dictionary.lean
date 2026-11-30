-- Prove2me | solution 1 for Formalism.L2.SG.NGDict.local_counting_bound_of_dictionary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:29:35.695407+00:00
-- url     : https://prove2.me/submissions/8c2f9c50-50a8-4a79-8c77-c30417ed4268

import Mathlib
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Definitions.hex_06.hex_34.Def_Formalism_FlagUnipotentLattices_GlobalAssemblyDoubled
import Definitions.hex_53.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGDict
import Theorems.hex_9f.hex_33.Thm_Formalism_L2_SG_NGDict_NGLeft_of_dict
import Theorems.hex_94.hex_b4.Thm_Formalism_MainNotions_KappaEndpoints_nongeneric_local_of_remainder


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGDict
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.MainNotions.BridgeLemma Formalism.MainNotions.KappaEndpoints
namespace Formalism.L2.SG.NGDict
theorem _root_.solution (k r : ℕ) (C : ℝ) (hk : 4 * r + 7 ≤ k) (hC1 : (gainBoundConstant 22 7 : ℝ) ≤ C) (hC2 : (nongenericConstantNoGain 22 : ℝ) ≤ C)
    (hG : Glue k r) (hD : DictAll k r) : Formalism.MainNotions.NonGenericAndKTwoTheorems.NonGenericLocalBound k r C :=
  nongeneric_local_of_remainder k r 22 7 C hk hC1 hC2 (NGLeft_of_dict k r hk hG hD)
end Formalism.L2.SG.NGDict
