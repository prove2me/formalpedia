-- Prove2me | solution 1 for GlobalTheory.GH.cmData0_negTwo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:00:34.360127+00:00
-- url     : https://prove2.me/submissions/b21c33d0-f847-48d8-b9cf-b2228ab0c140

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_e8.hex_58.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_CcKPrimitive
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IsRationalUnitaryDeterminantMap
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_GH_CMData0_of_cmData
import Theorems.hex_eb.hex_bd.Thm_GlobalTheory_Mem_Chr_cmData_negTwo


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open GlobalTheory GlobalTheory.GH
namespace GlobalTheory.GH
theorem _root_.solution : CMData0 ℚ negTwoConj (fun w : InfinitePlace NegTwoField => w.embedding) :=
  CMData0.of_cmData cmData_negTwo
end GlobalTheory.GH
