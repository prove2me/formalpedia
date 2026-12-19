-- Prove2me | solution 1 for CVQKD.Discrete.tested_square
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:26:28.051266+00:00
-- url     : https://prove2.me/submissions/7aac077a-01b0-444f-8cf0-438ab3923b23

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
import Theorems.hex_a9.hex_64.Thm_CVQKD_Discrete_tested_meas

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

theorem solution [IsFiniteMeasure μ] {F : X → Wave n} (hf : boundedRows μ L F)
    (U : ModeUnitary n) (r : Words n m) :
    ∀ᵐ y ∂volume, MemLp (testedRow T L U F r y) 2 μ := by
  obtain ⟨hm,c,hc⟩ := hf
  filter_upwards [(tested_meas T L hm U r).prodMk_right] with y hy
  refine (memLp_two_iff_integrable_sq_norm hy).mpr ?_
  refine (integrable_const (|c|)).mono' (hy.norm.pow 2) ?_
  filter_upwards [hc] with x hx
  change ‖‖testedRow T L U F r y x‖^2‖ ≤ |c|
  rw [Real.norm_of_nonneg (sq_nonneg _),testedRow]
  split
  · exact (hx U r y).trans (le_abs_self c)
  · simp
