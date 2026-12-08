-- Prove2me | solution 2 for FourierJacobi.Measure.measurableSet_determinant_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:40:04.623611+00:00
-- url     : https://prove2.me/submissions/14867f6d-92b7-4467-b1c4-ae58b773a4e3

import Mathlib.NumberTheory.LocalField.Basic
import Definitions.hex_6f.hex_36.Def_FourierJacobi_Valuations_LocalField
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp
import Definitions.hex_0d.hex_07.Def_FourierJacobi_Measure_NullSets
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open FourierJacobi FourierJacobi.Measure
variable {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalRing K]
  [SecondCountableTopology K]
  [T2Space K] [MeasurableSpace K] [BorelSpace K]
  (μ ν : MeasureTheory.Measure K) [NullSingletonClass ν]
theorem solution (z : K) :
    MeasurableSet {p : K × K | p.2 ^ 2 - p.1 * z = 0} := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
