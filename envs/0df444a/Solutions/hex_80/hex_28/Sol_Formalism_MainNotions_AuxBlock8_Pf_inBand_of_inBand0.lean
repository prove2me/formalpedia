-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.inBand_of_inBand0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:35:50.98169+00:00
-- url     : https://prove2.me/submissions/2d5201ec-e241-48ff-9ecf-c8fa222e250d

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Mathlib.NumberTheory.Harmonic.Bounds
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (D : D7) (K : Consts) (s : Scale) (h : rho D K s ≤ rhoB D K s) (p : ℕ)
    (hb : InBand0 D K s p) : InBand D K s p := by
  obtain ⟨h1, h2, d, hd, hl, hu⟩ := hb
  have hX : 0 ≤ s.X' := le_trans (Nat.cast_nonneg p) h2.le
  unfold InBand
  refine ⟨h1, h2, d, hd, le_trans ?_ hl, le_trans hu ?_⟩
  · exact mul_le_mul_of_nonneg_left (by linarith) hX
  · exact mul_le_mul_of_nonneg_left (by linarith) hX
end Formalism.MainNotions.AuxBlock8.Pf
