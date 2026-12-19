-- Prove2me | solution 1 for CVQKD.Discrete.measurable_upperDensity
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:39:10.415739+00:00
-- url     : https://prove2.me/submissions/cf2f71c0-b6d2-42e7-9b23-760899da2759

import Definitions.hex_4b.hex_42.Def_CVQKD_Discrete_Recovery_Field
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_6c.hex_34.Def_CVQKD_Discrete_Recovery_RecordKets
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_80.hex_71.Def_CVQKD_Discrete_Recovery_TensorScore
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_18.hex_b0.Thm_CVQKD_Discrete_fieldPrice_formula

noncomputable section

/-! The continuous quadratic form and its normalization, including s = 0. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
variable {n m l : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem solution (s h a : ℝ) (ψ : Joint n H) (R : H →L[ℂ] H) :
    Measurable (upperDensity s h a ψ R) := by
  unfold upperDensity
  simp only [fieldPrice_formula, mass]
  exact (measurable_const.mul
    ((continuous_const.mul (continuous_jointScore h a)).rexp.measurable.ennreal_ofReal)).mul
      ((R.continuous.comp (continuous_recordVector ψ)).norm.pow 2).measurable.ennreal_ofReal
