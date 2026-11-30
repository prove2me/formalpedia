-- Prove2me | solution 1 for P2M_CoverDenseAlt_Rename__homogIdeal_map_d04c8dfcbde8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:35:46.266383+00:00
-- url     : https://prove2.me/submissions/c29a9c7c-0993-4337-ab93-787c109078d2

import Definitions.hex_52.hex_a5.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_HeightRecRFull
import Definitions.hex_a8.hex_2a.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_PtsIntegralMap
import Theorems.hex_e5.hex_6e.Thm_P2M_CoverDenseAlt_Rename__homog_ren_3b06bf368d3f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CoverDenseAlt CoverDenseAlt.Rename₂
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights
variable {K : Type} [Fintype K] {ι ι' : K → Type} [∀ k, Fintype (ι k)] [∀ k, Fintype (ι' k)]
  (e : ∀ k, ι k ≃ ι' k)
omit [Fintype K]
namespace CoverDenseAlt.Rename₂
theorem _root_.solution {V : Ideal (MRing ι)} (h : IsMultiHomogIdeal V) : IsMultiHomogIdeal (V.map (ren e)) := by
  obtain ⟨S, hS, rfl⟩ := h
  refine ⟨ren e '' S, ?_, Ideal.map_span _ _⟩
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨a, ha⟩ := hS f hf
  exact ⟨a, homog_ren e ha⟩
end CoverDenseAlt.Rename₂
