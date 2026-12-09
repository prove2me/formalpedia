-- Prove2me | solution 1 for GlobalTheory.CovTop.Hypotheses3.quoted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T18:42:39.554373+00:00
-- url     : https://prove2.me/submissions/e9b96679-6fc5-400b-b4a2-f3983f97e63e

import Mathlib
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_1d.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DeRhamVectorExtension_93df79d54dfc125a
import Definitions.hex_67.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChowFormIntExistsAndChowFormExists
import Definitions.hex_e2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WellChosen
import Definitions.hex_3a.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Hypotheses3
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_86.hex_1e.Thm_GlobalTheory_CovTop_Hypotheses2_q12
import Theorems.hex_04.hex_fb.Thm_GlobalTheory_Published_chowFormIntExists_holds
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CovTop
namespace GlobalTheory.CovTop
namespace Hypotheses3
theorem _root_.solution (h : Hypotheses3) : GlobalTheory.HSCore.Quoted :=
  ⟨h.base.q6, h.base.q8, h.base.q13, h.base.q7, h.base.q10, GlobalTheory.Published.chowFormIntExists_holds, h.g4, h.base.q12⟩
end Hypotheses3
end GlobalTheory.CovTop
