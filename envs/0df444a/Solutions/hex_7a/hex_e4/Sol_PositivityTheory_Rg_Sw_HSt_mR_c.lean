-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.mR_c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:34:42.834476+00:00
-- url     : https://prove2.me/submissions/3e6669a8-157c-45be-bfce-e1b7b10721cf

import Mathlib
import Definitions.hex_51.hex_cc.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_HolLeadHol
import Definitions.hex_f9.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_RowsBlocks
import Definitions.hex_1c.hex_35.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_SphericalSectionConjugationSwap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set
open scoped NNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.HSt
theorem _root_.solution (y : GR n) : mR (cHom n y) = epsM n * mR y * epsM n := rfl
end PositivityTheory.Rg.Sw.HSt
