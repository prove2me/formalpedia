-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.processCost_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:25:37.128322+00:00
-- url     : https://prove2.me/submissions/3357b9ab-e7b4-4cf7-836c-dd813996efbb

import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
import Definitions.hex_67.hex_63.Def_FD1D_KernelBridge
import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Definitions.hex_a8.hex_63.Def_FD1D_TrajectoryBridge
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Theorems.hex_65.hex_94.Thm_FD1D_V5_ContinuousProcess_processCost_measurable
import Theorems.hex_93.hex_c1.Thm_FD1D_V5_ContinuousProcess_processCost_nonneg
import Theorems.hex_92.hex_29.Thm_FD1D_V5_ContinuousProcess_processCost_le_one

set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory unitInterval
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}
namespace FD1D.V5.ContinuousProcess
theorem _root_.solution
    (L : ℕ) (a : ℝ) (fallback : Fin m)
    (μ : Measure (ProcessState m)) [IsFiniteMeasure μ] :
    Integrable (processCost L a fallback) μ := by
  apply Integrable.of_bound
    (processCost_measurable L a fallback).aestronglyMeasurable 1
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg
    (processCost_nonneg L a fallback z)]
  exact processCost_le_one L a fallback z
end FD1D.V5.ContinuousProcess
