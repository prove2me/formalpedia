-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.thSph_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:14:05.228295+00:00
-- url     : https://prove2.me/submissions/ee095b04-05a5-4804-b791-16e76e25c966

import Definitions.hex_23.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ThSphA
import Definitions.hex_52.hex_4e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ThSphC
import Definitions.hex_d6.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ThSphB
import Definitions.hex_55.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ThSphOf
import Theorems.hex_54.hex_54.Thm_P2M_PositivityTheory_Rg_Sw_AbsSt_thSph_of__4aee200cd07f
import Theorems.hex_0a.hex_72.Thm_PositivityTheory_Rg_Sw_AbsSt_helpA
import Theorems.hex_87.hex_24.Thm_PositivityTheory_Rg_Sw_AbsSt_helpC


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
namespace PositivityTheory.Rg.Sw.AbsSt
theorem _root_.solution : KAK → Mult → DerivativeVacuumDilations → Sph → SecZero → HolParam → LC → NullIff → ThSph :=
  fun hKAK hMult hD hSph hSZ hHP hLC _ => thSph_of' helpA helpC hKAK hMult hD hSph hSZ hHP hLC
end PositivityTheory.Rg.Sw.AbsSt
