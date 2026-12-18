-- Prove2me | solution 1 for Formalism.L2.DIV.LvlWire.level_lines_of_family_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:11:51.264487+00:00
-- url     : https://prove2.me/submissions/a3de0db3-e5e1-4c21-8267-8f1e58732885

import Definitions.hex_5a.hex_bc.Def_Formalism_SharpRestriction_Divisibility_HookProducts_HhOfInputs
import Definitions.hex_0b.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalLinkOfBranchIdentitiesAndMultiplicity
import Definitions.hex_5b.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_LogXLowerFamilyOfTheorems
import Definitions.hex_f7.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_HeckeRamifiedZeroAll
import Definitions.hex_97.hex_6f.Def_Formalism_LocalToGlobal_ClassOfRecordOfChoice
import Definitions.hex_87.hex_0d.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityRemainder_NoColumnCase_LvlWire
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_04.hex_73.Thm_Formalism_MainNotions_lvlF_of
import Theorems.hex_f1.hex_71.Thm_Formalism_MainNotions_product_first_zeroth_parts_ramified_rank_lines_of_full


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.LvlWire
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory Formalism.MainNotions.RT
variable {eps : ℝ}
namespace Formalism.L2.DIV.LvlWire
theorem _root_.solution (Fm : FamP eps) (crystallineComparison : ℝ) (h10 : product_first_zeroth_parts.ConclusionOnFamily Fm crystallineComparison) (hTu : TuSize Fm) : J.LvlF Fm := by
  obtain ⟨a, h⟩ := h10
  refine lvlF_of Fm (Formalism.L2.GlobalTheoryTheory.Places.settingF_of Fm hTu)
    ⟨a, fun x hx _ i u hS => product_first_zeroth_parts.ramified_rank_lines_of_full (h x hx i u hS).2.1⟩
    ⟨a, fun x hx _ i u hS w hw => ⟨((h x hx i u hS).2.2.2.2.1 w hw).1, ((h x hx i u hS).2.2.2.2.1 w hw).2.2⟩⟩
end Formalism.L2.DIV.LvlWire
