-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.processLawFrom_eq_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:40:31.402652+00:00
-- url     : https://prove2.me/submissions/63f59326-5b6d-48ef-a20b-1f0e4bf3e968

import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Definitions.hex_37.hex_68.Def_FD1D_V5_InitialProcess
import Theorems.hex_66.hex_59.Thm_FD1D_V5_ContinuousProcess_processKernel_comp_product


set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}
namespace FD1D.V5.ContinuousProcess
theorem _root_.solution
    (μ₀ : Measure (SpatialState m)) [IsProbabilityMeasure μ₀]
    (a : ℝ) (fallback : Fin m) (t : ℕ) :
    processLawFrom (L := L) μ₀ a fallback t =
      (spatialLawFrom (L := L) μ₀ a fallback t).prod noiseLaw := by
  induction t with
  | zero =>
      rfl
  | succ t ih =>
      rw [processLawFrom, TrajectoryBridge.iterateLaw_succ]
      change
        processKernel (L := L) a fallback ∘ₘ
            processLawFrom (L := L) μ₀ a fallback t =
          (spatialLawFrom (L := L) μ₀ a fallback (t + 1)).prod noiseLaw
      rw [ih, processKernel_comp_product, spatialLawFrom_succ]
end FD1D.V5.ContinuousProcess
