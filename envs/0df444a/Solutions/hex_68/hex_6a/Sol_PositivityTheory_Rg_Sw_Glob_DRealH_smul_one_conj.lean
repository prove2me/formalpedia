-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.DRealH.smul_one_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T22:26:05.034612+00:00
-- url     : https://prove2.me/submissions/cb923e10-aff6-426c-aac5-2f79a33e638f

import Definitions.hex_d9.hex_30.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DifferenceQuotientIsometryExchangeAlt
import Definitions.hex_75.hex_8b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_SmulOneConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
open PositivityTheory.Rg.Sw.Glob.DRealH
variable {n : ℕ}
variable {A B C D : Matrix (Fin n) (Fin n) ℂ}
namespace PositivityTheory.Rg.Sw.Glob.DRealH
theorem _root_.solution (w : ℂ) : ((w • (1 : Matrix (Fin n) (Fin n) ℂ)))ᴴ = (star w) • 1 := by
  rw [conjTranspose_smul, conjTranspose_one]
end PositivityTheory.Rg.Sw.Glob.DRealH
