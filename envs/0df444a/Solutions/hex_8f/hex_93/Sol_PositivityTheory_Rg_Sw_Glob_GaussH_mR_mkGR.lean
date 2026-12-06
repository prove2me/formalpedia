-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.GaussH.mR_mkGR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:49:57.059147+00:00
-- url     : https://prove2.me/submissions/39c52d5d-05d6-4e5b-a900-5294cfa7ec74

import Definitions.hex_da.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GaussE
import Definitions.hex_b0.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GaussF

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
theorem _root_.solution (M : M2 n) (hM : M.det ≠ 0) (hG : InG M) : mR (mkGR M hM hG) = M := rfl
end PositivityTheory.Rg.Sw.Glob.GaussH
