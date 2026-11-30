-- Prove2me | solution 1 for P2M_CoverDenseAlt_Rename__arithVar_map_3f488066e01c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:21:51.540065+00:00
-- url     : https://prove2.me/submissions/91fc27fb-6875-46dc-b804-d083f2dc8aa0

import Definitions.hex_52.hex_a5.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_HeightRecRFull
import Definitions.hex_a8.hex_2a.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_PtsIntegralMap
import Theorems.hex_21.hex_a8.Thm_P2M_CoverDenseAlt_Rename__relevant_iff_d969656bb823
import Theorems.hex_c1.hex_29.Thm_P2M_CoverDenseAlt_Rename__comap_C_c3bfde6a67f4
import Theorems.hex_4a.hex_4f.Thm_P2M_CoverDenseAlt_Rename__homogIdeal_map_d04c8dfcbde8
import Theorems.hex_57.hex_84.Thm_P2M_GroundTheory_Heights__Heights_isPrime_map_ringEquiv_iff_9444e6a7af2b
import Theorems.hex_3a.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_ringKrullDim_quotient_map_34db07ffdc36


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
namespace CoverDenseAlt.Rename₂
theorem _root_.solution {V : Ideal (MRing ι)} {d : ℕ} (h : IsArithVar V d) : IsArithVar (V.map (ren e)) d := by
  obtain ⟨hne, ⟨hp, hh, hr⟩, hhor, hdim⟩ := h
  refine ⟨hne, ⟨(isPrime_map_ringEquiv_iff _ V).2 hp, homogIdeal_map e hh, (relevant_iff e V).2 hr⟩, ?_, ?_⟩
  · unfold IsHorizontal
    rw [comap_C]
    exact hhor
  · rw [ringKrullDim_quotient_map, hdim]
end CoverDenseAlt.Rename₂
