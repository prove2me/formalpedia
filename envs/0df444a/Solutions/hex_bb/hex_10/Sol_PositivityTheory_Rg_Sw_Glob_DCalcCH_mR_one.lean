-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.DCalcCH.mR_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:13:58.268584+00:00
-- url     : https://prove2.me/submissions/c6717de7-c9b5-411a-b33e-094ef100504d

import Definitions.hex_c6.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DCalcB
import Definitions.hex_ca.hex_81.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DCalcC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
open PositivityTheory.Rg.Sw.Glob.DCalcCH
open DCalcH DCalcBH
variable {m n : ℕ}
namespace PositivityTheory.Rg.Sw.Glob.DCalcCH
theorem _root_.solution : mR (1 : GR n) = 1 := rfl
end PositivityTheory.Rg.Sw.Glob.DCalcCH
