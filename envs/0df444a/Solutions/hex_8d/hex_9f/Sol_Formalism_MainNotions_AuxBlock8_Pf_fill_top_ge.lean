-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.fill_top_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:24:17.401278+00:00
-- url     : https://prove2.me/submissions/2e7e6387-3701-453b-9160-8879964fc346

import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral
import Theorems.hex_97.hex_b6.Thm_Formalism_MainNotions_AuxBlock8_Pf_fill_top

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
theorem _root_.solution (X : Inst D L) (b : HH D → ℤ) (hb : ∀ t ∈ D.host.TT, L.sc.b' ≤ (b t : ℝ)) (j : ℕ) (s : HH D)
    (hs : s ∈ D.host.TT) : L.sc.b' + L.sc.b' / L.sc.x ≤ fill X b j (false, s) := by
  rw [fill_top X b j s hs]
  have h1 := hb s hs
  have h2 := (X.off_top j (false, s) ⟨rfl, hs⟩).1
  linarith
end Formalism.MainNotions.AuxBlock8.Pf
