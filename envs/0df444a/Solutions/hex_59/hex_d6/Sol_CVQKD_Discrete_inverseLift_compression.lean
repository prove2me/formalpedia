-- Prove2me | solution 1 for CVQKD.Discrete.inverseLift_compression
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:34:24.327619+00:00
-- url     : https://prove2.me/submissions/3f101854-137d-436c-b39e-c72cef77c514

import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_14.hex_6f.Def_CVQKD_Discrete_InverseColumns
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_c4.hex_de.Def_CVQKD_Discrete_TiltedEffect
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Theorems.hex_73.hex_f4.Thm_CVQKD_Discrete_inner_inverseKet

noncomputable section

/-! Exact compression of the full inverse to an arbitrary number cutoff.
The inverse is only specified on the range of the number embedding. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
open CVQKD
open CVQKD.Discrete
open ContinuousLinearMap

theorem solution (m : ℕ) {d : ℝ} {w : ℂ} (hd : ValidTilt d w) (g : ℝ) :
    (numberExtract m).comp (inverseLift m d w g) =
      (Real.exp g : ℂ) • (inverseFactor m d w).comp (adjoint (inverseFactor m d w)) := by
  apply levels_ext
  intro j
  apply PiLp.ext
  intro i
  simp only [comp_apply, inverseLift, modeColumns_unit, numberExtract_apply, inner_inverseKet hd,
    _root_.smul_apply, PiLp.smul_apply, smul_eq_mul, inverseFactor,
    levelMatrix_apply, levelMatrix_adjoint_unit]
