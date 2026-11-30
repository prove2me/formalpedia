-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.trajectoryLawFrom_count_marginal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:51:51.266133+00:00
-- url     : https://prove2.me/submissions/5c4b9600-9532-47b6-8475-0414051f9dda

import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Definitions.hex_37.hex_68.Def_FD1D_V5_InitialProcess
import Theorems.hex_ce.hex_e4.Thm_FD1D_V5_ContinuousProcess_map_spatialCount_spatialLawFrom
import Theorems.hex_a0.hex_68.Thm_FD1D_V5_ContinuousProcess_processLawFrom_eq_product
import Theorems.hex_70.hex_b6.Thm_FD1D_V5_ContinuousProcess_trajectoryLawFrom_marginal
import Theorems.hex_e4.hex_1a.Thm_FD1D_V5_spatialCount_measurable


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
    (ν₀ : FiniteLaw (InventoryState (DyadicNode L) m))
    (hμ₀ : Measure.map (spatialCount L) μ₀ = ν₀.toMeasure)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (fallback : Fin m) (t : ℕ) :
    Measure.map
        (fun path : ℕ → ProcessState m =>
          spatialCount L (path t).1)
        (trajectoryLawFrom (L := L) μ₀ a fallback) =
      ((Dynamics.kernel
        (L := L) (m := m) a ha hm).iterate t ν₀).toMeasure := by
  have hrewrite :
      Measure.map
          (fun path : ℕ → ProcessState m =>
            spatialCount L (path t).1)
          (trajectoryLawFrom (L := L) μ₀ a fallback) =
        Measure.map (spatialCount L)
          (Measure.map Prod.fst
            (Measure.map (fun path : ℕ → ProcessState m => path t)
              (trajectoryLawFrom (L := L) μ₀ a fallback))) := by
    symm
    rw [Measure.map_map (spatialCount_measurable L) measurable_fst]
    rw [Measure.map_map
      ((spatialCount_measurable L).comp measurable_fst)
      (measurable_pi_apply t)]
    rfl
  rw [hrewrite]
  rw [trajectoryLawFrom_marginal]
  rw [processLawFrom_eq_product]
  rw [Measure.map_fst_prod, measure_univ, one_smul]
  exact map_spatialCount_spatialLawFrom μ₀ ν₀ hμ₀
    a ha hm fallback t
end FD1D.V5.ContinuousProcess
