-- Prove2me | solution 1 for CVQKD.Energy.opticalCoeff_pair_integral_polar
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:57.980742+00:00
-- url     : https://prove2.me/submissions/2cf9a096-9a7e-43cb-ae71-ff0f85294d64

import Definitions.hex_2a.hex_d5.Def_CVQKD_Energy_GammaTail
import Definitions.hex_68.hex_3a.Def_CVQKD_Energy_OpticalMoments
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_1d.hex_6c.Def_CVQKD_Heterodyne_CoefficientMoments
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Theorems.hex_47.hex_b9.Thm_CVQKD_Energy_integral_homogeneous_radial
import Theorems.hex_70.hex_b6.Thm_CVQKD_Energy_opticalCoeff_pair_radial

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
variable [Nonempty M]
omit [DecidableEq M]

theorem solution (d e : Occupation M) :
    (∫ α : Amplitudes M, conj (opticalCoeff α d) * opticalCoeff α e) =
      (radialGaussianMoment (Fintype.card M) (d.degree + e.degree) : ℂ) *
        angularCoeffMoment d e := by
  have hi : Integrable (fun α : Amplitudes M => (Real.exp (-‖α‖ ^ 2) : ℂ) *
      (conj (exponentialCoeff α d) * exponentialCoeff α e)) volume :=
    (integrable_opticalCoeff_inner d e).congr
      (Filter.Eventually.of_forall (fun α => opticalCoeff_pair_radial α d e))
  simp_rw [opticalCoeff_pair_radial]
  rw [integral_homogeneous_radial volume
    (fun α : Amplitudes M => conj (exponentialCoeff α d) * exponentialCoeff α e)
    (fun r => (Real.exp (-r ^ 2) : ℂ)) (d.degree + e.degree)
    (fun r _ α => exponentialCoeff_pair_homogeneous r α d e) hi]
  rw [amplitude_real_finrank]
  congr 1
  simp only [Complex.real_smul, ← Complex.ofReal_mul, integral_complex_ofReal,
    radialGaussianMoment]
