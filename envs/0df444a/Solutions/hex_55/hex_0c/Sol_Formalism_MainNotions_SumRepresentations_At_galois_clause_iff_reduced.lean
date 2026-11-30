-- Prove2me | solution 1 for Formalism.MainNotions.SumRepresentations.At.galois_clause_iff_reduced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:32:52.490378+00:00
-- url     : https://prove2.me/submissions/9e24001b-a159-4eda-a540-bf74d7f919ca

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Theorems.hex_a4.hex_f0.Thm_Formalism_MainNotions_SumRepresentations_quad_of_split
import Theorems.hex_2d.hex_10.Thm_Formalism_MainNotions_SumRepresentations_Y_of_b
import Theorems.hex_d2.hex_06.Thm_Formalism_MainNotions_SumRepresentations_Y_of_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SumRepresentations
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal Topology
open Formalism.MainNotions.SumRepresentations.At
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
namespace Formalism.MainNotions.SumRepresentations.At
theorem _root_.solution (i : N.Loc) (hDel : Del N i) : ConclusionG5 N A i ↔ ReducedGaloisClause N A i := by
  constructor
  · intro h hg r hr w hw hl
    obtain ⟨ha, hb, hc⟩ := h hg r hr w hw hl
    exact ⟨fun hq x => (ha hq x).2, hb, fun hS => (hc hS).2⟩
  · intro h hg r hr w hw hl
    obtain ⟨ha, hb, hc⟩ := h hg r hr w hw hl
    refine ⟨fun hq x => ⟨fun γ hγ => quad_of_split N r (ha hq x) γ γ hγ hγ, ha hq x⟩, hb,
      fun hS => ⟨?_, hc hS⟩⟩
    intro ρ π S hG c φ hφ γ hγ
    rcases ((N.S_def i w).1 hS).1 with h0 | h1 | hp
    · obtain ⟨Pp, hu, hk⟩ := hb ⟨0, h0⟩ hS
      exact Y_of_b N r hG w hl Pp hu hk c φ hφ γ hγ
    · obtain ⟨Pp, hu, hk⟩ := hb ⟨1, h1⟩ hS
      exact Y_of_b N r hG w hl Pp hu hk c φ hφ γ hγ
    · refine Y_of_a N r hG w hl (hDel w hS hp) (ha ?_) c φ hφ γ hγ
      by_cases hlp : N.l i = H.pde
      · rw [if_pos hlp] at hp
        exact Or.inr (Or.inr ⟨hlp, hp⟩)
      · rw [if_neg hlp] at hp
        exact Or.inr (Or.inl hp)
end Formalism.MainNotions.SumRepresentations.At
