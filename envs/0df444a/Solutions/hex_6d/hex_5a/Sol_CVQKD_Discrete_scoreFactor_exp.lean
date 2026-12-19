-- Prove2me | solution 1 for CVQKD.Discrete.scoreFactor_exp
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:34:50.174711+00:00
-- url     : https://prove2.me/submissions/8c6fca9a-ee2d-4066-a0e3-62b708b36490

import Definitions.hex_91.hex_72.Def_CVQKD_Discrete_CreationFactor
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_8c.hex_98.Def_CVQKD_Discrete_InverseRow
import Definitions.hex_5f.hex_ac.Def_CVQKD_Discrete_OpticalScore
import Theorems.hex_38.hex_b9.Thm_CVQKD_Discrete_inverseFactor_exp

noncomputable section

/-! The displaced single-mode inverse and the optimal comparison for a fixed
complex record. All label maps act on the extracted coefficients only. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
open CVQKD
open CVQKD.Discrete
open ContinuousLinearMap

theorem solution (m : ℕ) (s h a : ℝ) (y : ℂ) :
    scoreFactor m s h a y = levelMatrix
      (NormedSpace.exp ((-((s : ℂ) * a * y)) • creationMatrix m) *
        Matrix.diagonal (fun j : Fin m => (Real.sqrt (1 + s * h) : ℂ) ^ (j.val + 1))) :=
  inverseFactor_exp m (1 + s * h) (scoreShift s a y)
