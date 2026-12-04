-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.Vac.nbE_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:29:56.270622+00:00
-- url     : https://prove2.me/submissions/f57c1807-9370-42c2-992d-b9436cd44587

import Definitions.hex_86.hex_8f.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocVacB
import Definitions.hex_4e.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocVacC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology Polynomial
open scoped ComplexConjugate
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.Vac
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.Glob.Vac
theorem _root_.solution : nbE (n := n) 0 = 1 := Subtype.ext (Units.ext nbar_zero)
end PositivityTheory.Rg.Sw.Glob.Vac
