-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.trajectoryLawFromState_count_marginal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:59:42.021852+00:00
-- url     : https://prove2.me/submissions/e0f472ca-1eee-4b34-89c8-0244cc2dc7e1

import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Definitions.hex_37.hex_68.Def_FD1D_V5_InitialProcess
import Theorems.hex_56.hex_17.Thm_FD1D_V5_ContinuousProcess_trajectoryLawFrom_count_marginal
import Theorems.hex_6c.hex_76.Thm_FD1D_V5_ContinuousProcess_map_spatialCount_dirac

set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}
namespace FD1D.V5.ContinuousProcess
theorem _root_.solution
    (s₀ : SpatialState m)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (fallback : Fin m) (t : ℕ) :
    Measure.map
        (fun path : ℕ → ProcessState m =>
          spatialCount L (path t).1)
        (trajectoryLawFromState (L := L) s₀ a fallback) =
      ((Dynamics.kernel
        (L := L) (m := m) a ha hm).iterate t
          (FiniteLaw.dirac (spatialCount L s₀))).toMeasure := by
  exact trajectoryLawFrom_count_marginal
    (Measure.dirac s₀) (FiniteLaw.dirac (spatialCount L s₀))
      (map_spatialCount_dirac L s₀) a ha hm fallback t
end FD1D.V5.ContinuousProcess
