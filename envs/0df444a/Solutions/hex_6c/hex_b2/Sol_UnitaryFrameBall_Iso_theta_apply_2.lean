-- Prove2me | solution 2 for UnitaryFrameBall.Iso.theta_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:10:56.755483+00:00
-- url     : https://prove2.me/submissions/3f674ee9-3dda-4d25-8d8d-fa6824a63751

import Definitions.hex_6c.hex_80.Def_Development_WeilBound_CoreStatements_ArcCellEmbeddings_Imports
import Definitions.hex_2f.hex_72.Def_Development_WeilBound_CoreStatements_ArcCellEmbeddings_TraceVolumeDimensionStandard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Matrix Metric Set GlobalTheory.SUVol GlobalTheory.CompanionTheory.Ar.abelian₂
open scoped ENNReal NNReal Pointwise
noncomputable section
open UnitaryFrameBall UnitaryFrameBall.Iso
variable {ι : Type} {r : ℕ}
variable {e : ι → Fin r → ℂ}
theorem solution (he : ∀ i a, e i a = 1 ∨ e i a = -1) (X : suLie (fun i => Matrix.diagonal (e i))) (i : ι)
    (a c : Fin r) : (theta he X).1 i a c = e i a * e i c * X.1 i a c := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
