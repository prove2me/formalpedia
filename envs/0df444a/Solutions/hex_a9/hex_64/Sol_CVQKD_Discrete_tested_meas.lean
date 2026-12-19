-- Prove2me | solution 1 for CVQKD.Discrete.tested_meas
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:25:51.313951+00:00
-- url     : https://prove2.me/submissions/6d4db2d0-b6f8-48b5-a614-91b18344c385

import Definitions.hex_30.hex_90.Def_CVQKD_Discrete_Assembly_Family
import Definitions.hex_82.hex_91.Def_CVQKD_Discrete_Assembly_Measurable
import Definitions.hex_fa.hex_c3.Def_CVQKD_Discrete_Assembly_Rotate
import Definitions.hex_a8.hex_a7.Def_CVQKD_Discrete_Assembly_Wave
import Definitions.hex_89.hex_36.Def_CVQKD_Discrete_Assembly_WaveCost
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_8b.hex_14.Def_CVQKD_Discrete_Recovery_Profile
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_1f.hex_fe.Thm_CVQKD_Discrete_ScoreTest_measurable_accepted
import Theorems.hex_ac.hex_de.Thm_CVQKD_Discrete_Wave_row

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
open MeasureTheory.Measure
variable (T : ScoreTest n m l) (L : Levels m →L[ℂ] Levels m)

theorem solution [SFinite μ] {F : X → Wave n} (hf : Wave.Meas μ F)
    (U : ModeUnitary n) (r : Words n m) :
    AEStronglyMeasurable (fun p : X × Outcome n => testedRow T L U F r p.2 p.1)
      (μ.prod volume) := by
  have hh := (Wave.row hf L U r).indicator (measurable_snd (T.measurable_accepted r))
  exact hh.congr (Eventually.of_forall fun p => by simp [Set.indicator,testedRow])
