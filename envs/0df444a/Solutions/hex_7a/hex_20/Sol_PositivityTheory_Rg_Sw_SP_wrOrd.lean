-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.SP.wrOrd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:21:16.691615+00:00
-- url     : https://prove2.me/submissions/e80c6cfa-98a5-4801-ad78-6b32a2fe265d

import Definitions.hex_c1.hex_d0.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_SPrimeOfMinor
import Definitions.hex_c8.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_MinorFormula
import Definitions.hex_4f.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MinorFormulas_SPrime
import Theorems.hex_4f.hex_ef.Thm_PositivityTheory_Rg_Sw_SP_minorFormula
import Theorems.hex_86.hex_fb.Thm_PositivityTheory_Rg_Sw_SP_wrOrd_of_minor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.SP
namespace PositivityTheory.Rg.Sw.SP
theorem _root_.solution : PositivityTheory.SiegelWeilFormula.Gen.WROrd := wrOrd_of_minor minorFormula
end PositivityTheory.Rg.Sw.SP
