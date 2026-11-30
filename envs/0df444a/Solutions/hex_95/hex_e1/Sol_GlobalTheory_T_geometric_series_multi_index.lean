-- Prove2me | solution 1 for GlobalTheory.T.geometric_series_multi_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:33:29.233985+00:00
-- url     : https://prove2.me/submissions/7fb5fc55-a2d0-4171-80e6-04d1d8544375

import Mathlib
import Definitions.hex_73.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricSeriesMultiIndex
import Mathlib
import Definitions.hex_b2.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricSeriesMultiIndexStatement
import Theorems.hex_a8.hex_22.Thm_GlobalTheory_tsum_prod_geom_zpow_ge


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {ι : Type} [Fintype ι] (a : ι → ℤ) (r : ι → ℂ), (∀ i, r i ≠ 0) → (∀ i, ‖r i‖ < 1) →
    Summable (fun k : ι → ℤ => ‖if (∀ i, a i ≤ k i) then ∏ i, r i ^ k i else 0‖) ∧
    ∑' k : ι → ℤ, (if (∀ i, a i ≤ k i) then ∏ i, r i ^ k i else 0) = ∏ i, r i ^ a i * (1 - r i)⁻¹ := by
  first | exact @GlobalTheory.tsum_prod_geom_zpow_ge | exact GlobalTheory.tsum_prod_geom_zpow_ge | (intros; apply GlobalTheory.tsum_prod_geom_zpow_ge <;> assumption)
end _root_.GlobalTheory.T
