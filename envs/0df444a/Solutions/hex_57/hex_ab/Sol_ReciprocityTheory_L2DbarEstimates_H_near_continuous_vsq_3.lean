-- Prove2me | solution 3 for ReciprocityTheory.L2DbarEstimates.H.near_continuous_vsq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:31:21.946632+00:00
-- url     : https://prove2.me/submissions/f6e5f62d-ae25-4a28-bd60-fecbaa9576fc

import Mathlib
import Definitions.hex_d8.hex_8b.Def_ReciprocityTheory_L2DbarEstimates_SkodaWeights_SmoothRLog
import Definitions.hex_25.hex_10.Def_ReciprocityTheory_L2DbarEstimates_SkodaWeights_WeightedIntegralEqLintegral
import Definitions.hex_4b.hex_ae.Def_ReciprocityTheory_L2DbarEstimates_SkodaWeights_NearContinuousOfSmoothR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.H
open MeasureTheory ReciprocityTheory.L2DbarEstimates
open scoped ENNReal InnerProductSpace
noncomputable section
theorem solution {M : Type*} [TopologicalSpace M] {p : ℕ} (g : Fin p → M → ℂ)
    (hg : ∀ l, Continuous (g l)) : Continuous (fun x => vsq (gv g x)) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold vsq; first | fun_prop | continuity | measurability | simp_all | aesop)
