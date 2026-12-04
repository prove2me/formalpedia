-- Prove2me | solution 1 for GlobalTheory.T.exists_gap_interval_avoiding_finite_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:31:10.196842+00:00
-- url     : https://prove2.me/submissions/84c9ff03-e86d-4c2d-91c9-bf777d4b8bdf

import Mathlib
import Definitions.hex_e0.hex_24.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_EigenvalueGapExists
import Definitions.hex_99.hex_3f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HsConjTranspose
import Definitions.hex_ad.hex_b5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_EigenvalueGapExistsStatement
import Theorems.hex_b4.hex_ff.Thm_GlobalTheory_CompanionTheory_UGeoGap_exists_gap_of_mem_Icc_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.L ReciprocityTheory.ChartRestriction.DS GlobalTheory.CompanionTheory.PSubFlag GlobalTheory.CompanionTheory.UGeo
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (l : Fin n → ℝ) (L : ℝ), 0 < L → (∀ i, 0 ≤ l i ∧ l i ≤ L) → (∃ i, l i = L) → ∃ r : ℕ, r < n ∧ ∀ i, l i < r * (L / (n + 1)) ∨ (r + 1) * (L / (n + 1)) ≤ l i := by
  first | exact @GlobalTheory.CompanionTheory.UGeoGap.exists_gap_of_mem_Icc_top | exact GlobalTheory.CompanionTheory.UGeoGap.exists_gap_of_mem_Icc_top | (intros; apply GlobalTheory.CompanionTheory.UGeoGap.exists_gap_of_mem_Icc_top <;> assumption)
end _root_.GlobalTheory.T
