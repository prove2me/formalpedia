-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.G5.inWin_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:09:44.806759+00:00
-- url     : https://prove2.me/submissions/eb582975-63d0-49f2-8d70-0e5db740a170

import Definitions.hex_85.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PrimeSums
import Definitions.hex_08.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SummableAndTsumLeTwoMulDivOfLeDivPow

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
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf.G5
theorem _root_.solution {a b : HH D → ℤ} (h : InWin L a b) {t : HH D} (ht : t ∈ D.host.TT) :
    (a t : ℝ) ≤ L.sc.a * (1 + thW D L.sc) := by
  have h1 := (h t ht).2.1
  unfold thW
  calc (a t : ℝ) ≤ L.sc.a + L.sc.a / ((D.R.k : ℝ) * L.sc.x ^ (Scale.A / 2)) := h1
    _ = L.sc.a * (1 + 1 / ((D.R.k : ℝ) * L.sc.x ^ (Scale.A / 2))) := by ring
end Formalism.MainNotions.AuxBlock8.Pf.G5
