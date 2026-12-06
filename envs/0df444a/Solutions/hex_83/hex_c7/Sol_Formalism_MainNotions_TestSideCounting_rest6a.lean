-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.rest6a
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T02:58:39.028809+00:00
-- url     : https://prove2.me/submissions/a9452e49-3e5b-4275-9205-d1c4124c8745

import Definitions.hex_65.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_TheoremIIClosedOfTestBound
import Definitions.hex_cc.hex_ba.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_TransStep
import Definitions.hex_0f.hex_fb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_SubstSPtrue
import Definitions.hex_1d.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_PrimStep
import Theorems.hex_80.hex_8c.Thm_Formalism_MainNotions_TestSideCounting_source_integrality_of_substitution
import Theorems.hex_61.hex_d2.Thm_Formalism_MainNotions_TestSideCounting_spStep
import Theorems.hex_59.hex_d5.Thm_Formalism_MainNotions_TestSideCounting_substPol
import Theorems.hex_0e.hex_c4.Thm_Formalism_MainNotions_TestSideCounting_transStep
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.Pf14
theorem solution (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) : SourcePrimitiveIntegrality D CLa Ck Crk Cdeg := by
  exact source_integrality_of_substitution transStep substPol 1 one_pos (fun C _ => spStep C) D CLa Ck Crk Cdeg
