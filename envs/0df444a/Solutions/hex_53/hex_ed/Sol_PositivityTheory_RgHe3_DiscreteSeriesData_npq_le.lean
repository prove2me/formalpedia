-- Prove2me | solution 1 for PositivityTheory.RgHe3.DiscreteSeriesData.npq_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:53:01.933875+00:00
-- url     : https://prove2.me/submissions/c2d8e0cb-3764-470d-b609-17ddc32f1a6d

import Definitions.hex_98.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Commutant
import Definitions.hex_93.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_HarishChandraMultiplicityBound
import Definitions.hex_f6.hex_fa.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Arbitrary
import Definitions.hex_4a.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ExistsKhwGenSubOfKType
import Definitions.hex_ef.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_DiscreteSeriesData_DiscreteSeriesDataHolds
import Theorems.hex_e6.hex_bb.Thm_PositivityTheory_RgHe3_DiscreteSeriesData_card_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
open PositivityTheory.RgHe3.DiscreteSeriesData
namespace PositivityTheory.RgHe3.DiscreteSeriesData
theorem _root_.solution {n : ℕ} (ε : Fin n → Bool) : (n : ℝ) * (pOf ε : ℝ) * (qOf ε : ℝ) ≤ (n : ℝ) ^ 3 := by
  have h1 : (pOf ε : ℝ) ≤ n := card_le _
  have h2 : (qOf ε : ℝ) ≤ n := card_le _
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h3 : (0 : ℝ) ≤ pOf ε := Nat.cast_nonneg _
  have h4 : (0 : ℝ) ≤ qOf ε := Nat.cast_nonneg _
  calc (n : ℝ) * (pOf ε : ℝ) * (qOf ε : ℝ) ≤ n * n * n := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h1 h0) h2 h4 (by positivity)
    _ = (n : ℝ) ^ 3 := by ring
end PositivityTheory.RgHe3.DiscreteSeriesData
