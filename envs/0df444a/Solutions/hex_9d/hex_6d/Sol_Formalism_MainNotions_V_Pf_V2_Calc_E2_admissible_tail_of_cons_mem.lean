-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E2.admissible_tail_of_cons_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:08:52.831809+00:00
-- url     : https://prove2.me/submissions/8a549e30-eea6-48fb-9d51-af28123fff44

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_9b.hex_14.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerIndependenceOfOrder

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
open Formalism.MainNotions.V.Pf.V2.Calc.E2
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
namespace Formalism.MainNotions.V.Pf.V2.Calc.E2
theorem _root_.solution [IsLocalRing B] (𝒜 : Deg k → Submodule B R) {d : Deg k} {s : R}
    {l : List (Deg k × R)} {J J' : Ideal R} (h : admitted 𝒜 ((d, s) :: l) J) (hJ : J ≤ J')
    (hs : s ∈ J') : admitted 𝒜 l J' := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, hN.trans (sup_le (hJ.trans le_sup_left) ?_)⟩
  rw [secs, Ideal.span_le]
  rintro x ⟨d0, hx⟩
  rcases List.mem_cons.1 hx with h | h
  · have hxs : x = s := (Prod.mk.inj h).2
    rw [hxs]
    exact Ideal.mem_sup_left hs
  · exact Ideal.mem_sup_right (Ideal.subset_span ⟨d0, h⟩)
end Formalism.MainNotions.V.Pf.V2.Calc.E2
