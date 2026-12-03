-- Prove2me | solution 1 for Arxiv1801_00461.model_apparent_admittance_x_minus_half
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-02T22:37:52.846625+00:00
-- url     : https://prove2.me/submissions/ecf266be-10a1-4b2c-8042-5df8045cbbd3

import Mathlib
import Definitions.hex_02.hex_70.Def_Arxiv1801_00461_Basic
import Theorems.hex_50.hex_d4.Thm_Arxiv1801_00461_model_case_x_pm_half

open MeasureTheory Filter Topology Arxiv1801_00461

theorem solution (s eps0 kappa : ℝ) (heps0 : 0 < eps0)
    (hkappa : 0 < kappa) (ω : ℝ) (hω : 0 < ω) :
    appAdmModel s eps0 kappa (-1 / 2) ω =
      (appCondDevModel eps0 kappa (-1 / 2) ω : ℂ) * (1 - Complex.I) + appAdmModelInf s eps0 ω := by
  have hm15 := (model_case_x_pm_half eps0 kappa heps0 hkappa).2.2.2.2 ω hω
  have hfac := hm15.2.2.2.2.2.1
  unfold appAdmModel appAdmModelInf
  have heps : (ω : ℂ) * (epsModel eps0 kappa (-1 / 2) ω : ℂ) =
      (omegaEpsDev eps0 kappa (-1 / 2) ω : ℂ) + (ω : ℂ) * (eps0 : ℂ) := by
    unfold omegaEpsDev
    push_cast
    ring
  rw [mul_assoc, heps]
  push_cast
  linear_combination hfac
