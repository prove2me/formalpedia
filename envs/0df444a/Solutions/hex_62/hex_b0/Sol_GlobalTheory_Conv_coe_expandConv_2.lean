-- Prove2me | solution 2 for GlobalTheory.Conv.coe_expandConv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:10.326715+00:00
-- url     : https://prove2.me/submissions/89d22b2c-7798-4e11-a813-e0c4cd36dc7d

import Mathlib
import Definitions.hex_d3.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemPuncturedRingIffPowerSeriesPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped PowerSeries LaurentSeries Topology ENNReal NNReal ContDiff
open Filter Metric
noncomputable section
open GlobalTheory GlobalTheory.Conv
variable (k : ℕ) (hk : k ≠ 0)
theorem solution (g : convSeries) :
    (expandConv k hk g : ℂ⟦X⟧) = PowerSeries.expand k hk g := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold PowerSeries.expand; first | rfl | simp_all | ring | omega | grind | aesop)
