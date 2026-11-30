-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E1.adm_of_section_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:10:20.093027+00:00
-- url     : https://prove2.me/submissions/8402c0e4-10b2-4dd0-8243-844dbccc99e8

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_37.hex_c5.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityExactSequence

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
open Formalism.MainNotions.V.Pf.V2.Calc.E1
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable {F' F F'' : GMod B R k} (S : SES F' F F'') (s : R) (d : Deg k)
namespace Formalism.MainNotions.V.Pf.V2.Calc.E1
theorem _root_.solution [IsLocalRing B] (𝒜 : Deg k → Submodule B R) {ts : List (Deg k × R)}
    {J J' : Ideal R} (h : admitted 𝒜 ((d, s) :: ts) J) (hJ : J ≤ J') (hs : s ∈ J') :
    admitted 𝒜 ts J' := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, hN.trans (sup_le (hJ.trans le_sup_left) ?_)⟩
  refine Ideal.span_le.2 ?_
  rintro t ⟨d', ht⟩
  rcases List.mem_cons.1 ht with h1 | h1
  · have h2 : t = s := (Prod.ext_iff.1 h1).2
    rw [h2]
    exact Ideal.mem_sup_left hs
  · exact Ideal.mem_sup_right (Ideal.subset_span ⟨d', h1⟩)
end Formalism.MainNotions.V.Pf.V2.Calc.E1
