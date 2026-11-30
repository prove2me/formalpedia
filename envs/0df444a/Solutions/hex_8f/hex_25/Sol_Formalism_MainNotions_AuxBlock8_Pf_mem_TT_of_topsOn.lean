-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.mem_TT_of_topsOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:53:31.985226+00:00
-- url     : https://prove2.me/submissions/261cda11-3c86-4826-914e-09bfa6e6fb6e

import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (X : Inst D L) (p : ℕ) (t0 s : HH D) (hs : s ∈ topsOn X p t0) : s ∈ D.host.TT := by
  unfold topsOn at hs
  exact (Finset.mem_filter.mp hs).1
end Formalism.MainNotions.AuxBlock8.Pf
