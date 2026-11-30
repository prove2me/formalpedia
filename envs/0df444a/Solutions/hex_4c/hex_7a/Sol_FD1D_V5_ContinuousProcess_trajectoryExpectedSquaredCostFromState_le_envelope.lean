-- Prove2me | solution 1 for FD1D.V5.ContinuousProcess.trajectoryExpectedSquaredCostFromState_le_envelope
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:10:38.580022+00:00
-- url     : https://prove2.me/submissions/4d28087a-fb39-4987-84f7-c132843beda1

import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Definitions.hex_37.hex_68.Def_FD1D_V5_InitialProcess
import Theorems.hex_c3.hex_2a.Thm_FD1D_V5_ContinuousProcess_trajectoryExpectedSquaredCostFrom_le_envelope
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
    trajectoryExpectedSquaredCostFromState (L := L) s₀ a hm fallback t ≤
      ((Dynamics.kernel
        (L := L) (m := m) a ha hm).iterate t
          (FiniteLaw.dirac (spatialCount L s₀))).expect
        (Transport.stateSquaredCostEnvelope a) := by
  exact trajectoryExpectedSquaredCostFrom_le_envelope
    (Measure.dirac s₀) (FiniteLaw.dirac (spatialCount L s₀))
      (map_spatialCount_dirac L s₀) a ha hm fallback t
end FD1D.V5.ContinuousProcess
