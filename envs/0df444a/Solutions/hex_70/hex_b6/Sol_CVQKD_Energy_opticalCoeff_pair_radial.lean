-- Prove2me | solution 1 for CVQKD.Energy.opticalCoeff_pair_radial
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:19.015056+00:00
-- url     : https://prove2.me/submissions/8dd664bb-c51c-47d2-bb6b-118b29230d01

import Definitions.hex_2a.hex_d5.Def_CVQKD_Energy_GammaTail
import Definitions.hex_68.hex_3a.Def_CVQKD_Energy_OpticalMoments
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_1d.hex_6c.Def_CVQKD_Heterodyne_CoefficientMoments
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent

noncomputable section

/-! Exact ball moments of the already constructed ordinary optical occupation
coefficients. Polar disintegration reduces the radial integral to Gamma;
the existing full optical moments fix every angular factor, including zero
off-diagonal factors. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
open MeasureTheory Set Metric
open CVQKD
open CVQKD.Energy
open CVQKD.Fock CVQKD.Heterodyne
variable {M : Type*} [Fintype M] [DecidableEq M]
omit [DecidableEq M]

theorem solution (α : Amplitudes M) (d e : Occupation M) :
    conj (opticalCoeff α d) * opticalCoeff α e =
      (Real.exp (-‖α‖ ^ 2) : ℂ) *
        (conj (exponentialCoeff α d) * exponentialCoeff α e) := by
  have he : (Real.exp (-‖α‖ ^ 2 / 2) : ℂ) * (Real.exp (-‖α‖ ^ 2 / 2) : ℂ) =
      (Real.exp (-‖α‖ ^ 2) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  simp only [opticalCoeff, map_mul, Complex.conj_ofReal]
  calc
    _ = ((Real.exp (-‖α‖ ^ 2 / 2) : ℂ) * (Real.exp (-‖α‖ ^ 2 / 2) : ℂ)) *
        (conj (exponentialCoeff α d) * exponentialCoeff α e) := by ring
    _ = _ := by rw [he]
