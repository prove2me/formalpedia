-- Prove2me | solution 3 for GroundTheory.Automorphic.UnitaryRep.ccToL1_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:53:28.412071+00:00
-- url     : https://prove2.me/submissions/76f95c5b-3152-4f24-afb2-f1ca59062283

import Mathlib
import Definitions.hex_8b.hex_f7.Def_GroundTheory_AutomorphicForms_TraceFormulaCompact
import Definitions.hex_37.hex_33.Def_GroundTheory_AutomorphicForms_CompactFormulaSums
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.UnitaryRep
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
theorem solution (f g : CompactlySupportedContinuousMap G ℂ) :
    ccToL1 μ (f + g) = ccToL1 μ f + ccToL1 μ g := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold ccToL1; first | rfl | ring | abel | norm_num | simp_all | grind)
