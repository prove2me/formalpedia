-- Prove2me | solution 1 for Malliavin.CameronMartin.realDensity_mul_neg_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T10:55:16.922001+00:00
-- url     : https://prove2.me/submissions/baa287ac-8bc6-459c-a696-65d839bdf5be

import Definitions.hex_21.hex_48.Def_Malliavin_CameronMartin
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Definitions.hex_cf.hex_aa.Def_Malliavin_CameronMartinTheorem
import Theorems.hex_02.hex_55.Thm_Malliavin_CameronMartin_density_toReal
import Theorems.hex_22.hex_0d.Thm_Malliavin_CameronMartin_densityExponent_zero
import Theorems.hex_86.hex_07.Thm_Malliavin_CameronMartin_realDensity_zero
import Theorems.hex_6b.hex_2a.Thm_Malliavin_CameronMartin_density_zero
import Theorems.hex_27.hex_8a.Thm_Malliavin_CameronMartin_densityExponent_neg_ae
import Theorems.hex_e6.hex_11.Thm_Malliavin_CameronMartin_covarianceMap_apply
import Theorems.hex_f5.hex_ec.Thm_Malliavin_CameronMartin_inclusion_apply
attribute [local simp] Malliavin.CameronMartin.covarianceMap_apply
attribute [local simp] Malliavin.CameronMartin.inclusion_apply


attribute [local simp] Malliavin.CameronMartin.density_toReal
attribute [local simp] Malliavin.CameronMartin.densityExponent_zero
attribute [local simp] Malliavin.CameronMartin.realDensity_zero
attribute [local simp] Malliavin.CameronMartin.density_zero

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Real Topology
noncomputable section
universe u v u_1 u_2 u_3 u_4 u_5 u_6 u_8
open Malliavin Malliavin.CameronMartin
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [CompleteSpace W] [MeasurableSpace W] [BorelSpace W]
  [SecondCountableTopology W]
  (μ : Measure W) [IsGaussian μ]
omit [CompleteSpace W] [SecondCountableTopology W]
namespace Malliavin.CameronMartin
theorem _root_.solution (h : Space μ) :
    (fun x ↦ realDensity μ h x * realDensity μ (-h) x) =ᵐ[μ]
      fun _ ↦ Real.exp (-‖h‖ ^ 2) := by
  filter_upwards [densityExponent_neg_ae μ h] with x hx
  simp only [realDensity]
  rw [hx, ← Real.exp_add]
  congr 1
  simp only [densityExponent]
  ring
end Malliavin.CameronMartin
