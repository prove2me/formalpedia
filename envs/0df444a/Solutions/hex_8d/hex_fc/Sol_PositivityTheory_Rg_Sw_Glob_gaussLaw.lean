-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.gaussLaw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:05:39.671767+00:00
-- url     : https://prove2.me/submissions/ec4394da-94e7-4882-944a-41d57296b307

import Definitions.hex_1e.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GaussFinal
import Definitions.hex_d7.hex_2a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_FTfact
import Definitions.hex_c9.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocCellA
import Definitions.hex_0b.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GaussClosed
import Theorems.hex_2d.hex_32.Thm_PositivityTheory_Rg_Sw_Glob_fTfact
import Theorems.hex_d6.hex_aa.Thm_PositivityTheory_Rg_Sw_Glob_gaussian_law_of_weil
import Theorems.hex_54.hex_1a.Thm_PositivityTheory_Rg_Sw_Glob_wEx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
namespace PositivityTheory.Rg.Sw.Glob
theorem _root_.solution : GaussLaw := gaussian_law_of_weil wEx fTfact
end PositivityTheory.Rg.Sw.Glob
