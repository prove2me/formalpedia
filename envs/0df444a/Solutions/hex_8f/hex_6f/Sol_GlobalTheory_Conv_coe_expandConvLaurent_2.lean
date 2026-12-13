-- Prove2me | solution 2 for GlobalTheory.Conv.coe_expandConvLaurent
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:34.131855+00:00
-- url     : https://prove2.me/submissions/637d290e-3cb1-4565-b7ec-af745fcde692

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
theorem solution (f : convLaurent) :
    (expandConvLaurent k hk f : ℂ⸨X⸩) = expandLaurent k hk f := by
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
  | (try unfold expandLaurent; first | rfl | simp_all | ring | omega | grind | aesop)
