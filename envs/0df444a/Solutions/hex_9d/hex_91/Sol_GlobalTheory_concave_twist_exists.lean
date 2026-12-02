-- Prove2me | solution 1 for GlobalTheory.concave_twist_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:16:26.449057+00:00
-- url     : https://prove2.me/submissions/7f101d7e-1fea-4189-97cd-1ab00f895ff6

import Mathlib
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_74.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConcaveTwistEtaInequalities
import Theorems.hex_ac.hex_8b.Thm_GlobalTheory_ConcaveTwist_twV_gt
import Theorems.hex_3f.hex_83.Thm_GlobalTheory_ConcaveTwist_hasDerivAt_twEta
import Theorems.hex_c0.hex_34.Thm_GlobalTheory_ConcaveTwist_hasDerivAt_twEta1
import Theorems.hex_e0.hex_c8.Thm_GlobalTheory_ConcaveTwist_contDiffOn_twEta
import Theorems.hex_73.hex_3c.Thm_GlobalTheory_ConcaveTwist_twEta_pos
import Theorems.hex_5c.hex_83.Thm_GlobalTheory_ConcaveTwist_twEta_bounds
import Theorems.hex_07.hex_24.Thm_GlobalTheory_ConcaveTwist_twEta_mid
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
open GlobalTheory.ConcaveTwist
namespace GlobalTheory
theorem _root_.solution : ∀ T : ℝ, 300 ≤ T → ∃ η η1 η2 : ℝ → ℝ, ContDiffOn ℝ ∞ η (Set.Ioi (-1/4)) ∧ (∀ y, -1/4 < y → 0 < η y ∧ HasDerivAt η (η1 y) y ∧ HasDerivAt η1 (η2 y) y) ∧ (∀ y, 0 ≤ y → 0 ≤ η1 y ∧ η1 y ≤ 2 ∧ 2 ≤ η y ∧ η2 y < 0 ∧ η y ≤ 2 + 2 * min y (T + 1) ∧ η y + η1 y ^ 2 / (-η2 y) ≤ 8 * (1 + (min y (T + 1)) ^ 2)) ∧ (∀ y, T - 1 ≤ y → y ≤ T + 1 → 3 / 16 ≤ -η2 y ∧ T ≤ η y) := by
  intro T hT
  refine ⟨twEta T, twEta1 T, twEta2 T, contDiffOn_twEta T, ?_, ?_, ?_⟩
  · intro y hy
    have hw : 0 < 1 + twV T y := by linarith [twV_gt T y hy]
    exact ⟨twEta_pos T y hy, hasDerivAt_twEta T y hw, hasDerivAt_twEta1 T y hw⟩
  · intro y hy
    exact twEta_bounds T y (by linarith) hy
  · intro y h1 h2
    exact twEta_mid T y (by linarith) h1 h2
end GlobalTheory
