-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.GaussH.inG_mR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:43:10.362033+00:00
-- url     : https://prove2.me/submissions/20059e17-1745-44b3-9893-5f7c96502778

import Definitions.hex_42.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GaussC
import Definitions.hex_cf.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GaussD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexOrder
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.GaussH
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.Glob.GaussH
theorem _root_.solution (y : GR n) : InG (mR y) := y.2
end PositivityTheory.Rg.Sw.Glob.GaussH
