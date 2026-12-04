-- Prove2me | solution 1 for PositivityTheory.rg.gu.whit.whitLeOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:30:16.984084+00:00
-- url     : https://prove2.me/submissions/22b184f5-6b1b-46ac-9734-4f85fea8d4f4

import Mathlib
import Definitions.hex_48.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_WhittakerCuspidal_WhitLeOneOfDict
import Definitions.hex_0d.hex_64.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_WhittakerCuspidal_UnipBEqUnipotent
import Definitions.hex_9a.hex_18.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_WhittakerCuspidal_RankDual
import Definitions.hex_9b.hex_7a.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_WhittakerCuspidal_WhitCuspOfSegCuspGeneric
import Theorems.hex_5e.hex_6f.Thm_PositivityTheory_rg_gu_whit_isAdmissible_iff
import Theorems.hex_e7.hex_d9.Thm_PositivityTheory_rg_gu_whit_rank_twJacquet_le_one_iff
import Theorems.hex_d2.hex_fc.Thm_PositivityTheory_rg_gu_whit_unipB_eq_unipotent
import Theorems.hex_0f.hex_cc.Thm_PositivityTheory_rg_gu_whit_whitChar_eq_psiN
import Theorems.hex_ee.hex_dc.Thm_PositivityTheory_rg_gu_whit_whitLeOne_of_dict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
open PositivityTheory PositivityTheory.rg PositivityTheory.rg.gu PositivityTheory.rg.gu.whit
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.rg.gu.whit
theorem _root_.solution : GlobalTheory.BZMir.Whit.WhitLeOne k :=
  whitLeOne_of_dict k (unipB_eq_unipotent k) (whitChar_eq_psiN k)
    (fun ρ N θ => rank_twJacquet_le_one_iff ρ N θ) (fun ρ => isAdmissible_iff ρ)
end PositivityTheory.rg.gu.whit
