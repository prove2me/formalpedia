-- Prove2me | solution 1 for Malliavin.timeDerivative_boundedSMul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T11:28:55.352612+00:00
-- url     : https://prove2.me/submissions/17a0efd4-ec5c-495e-add3-07fe93fc8dde

import Definitions.hex_ff.hex_5c.Def_Malliavin_WienerIntegral
import Definitions.hex_c8.hex_96.Def_Malliavin_FubiniLift
import Definitions.hex_5f.hex_10.Def_Malliavin_MalliavinDerivative
import Mathlib.Tactic.Recall
import Definitions.hex_2f.hex_23.Def_Malliavin_TimeDerivative
import Theorems.hex_6d.hex_18.Thm_P2M_Malliavin_compLp___boundedSMul_3f896ab5bcad
import Theorems.hex_e6.hex_11.Thm_Malliavin_CameronMartin_covarianceMap_apply
import Theorems.hex_22.hex_0d.Thm_Malliavin_CameronMartin_densityExponent_zero
import Theorems.hex_02.hex_55.Thm_Malliavin_CameronMartin_density_toReal
import Theorems.hex_6b.hex_2a.Thm_Malliavin_CameronMartin_density_zero
import Theorems.hex_f5.hex_7a.Thm_Malliavin_CameronMartin_expectationMap_apply
import Theorems.hex_f5.hex_ec.Thm_Malliavin_CameronMartin_inclusion_apply
import Theorems.hex_86.hex_07.Thm_Malliavin_CameronMartin_realDensity_zero
import Theorems.hex_89.hex_4e.Thm_Malliavin_CameronMartin_translated_zero
import Theorems.hex_07.hex_56.Thm_Malliavin_fubiniLift_boundedSMul
import Theorems.hex_4d.hex_f7.Thm_Malliavin_mem_symmetricSubmodule
attribute [local simp] Malliavin.CameronMartin.covarianceMap_apply
attribute [local simp] Malliavin.CameronMartin.densityExponent_zero
attribute [local simp] Malliavin.CameronMartin.density_toReal
attribute [local simp] Malliavin.CameronMartin.density_zero
attribute [local simp] Malliavin.CameronMartin.expectationMap_apply
attribute [local simp] Malliavin.CameronMartin.inclusion_apply
attribute [local simp] Malliavin.CameronMartin.realDensity_zero
attribute [local simp] Malliavin.CameronMartin.translated_zero
attribute [local simp] Malliavin.mem_symmetricSubmodule



set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace
open Malliavin
open CameronMartin
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [CompleteSpace W] [MeasurableSpace W] [BorelSpace W]
  [SecondCountableTopology W]
  {P : Measure W} [IsGaussian P] {B : ℝ≥0 → W → ℝ}
namespace Malliavin
theorem _root_.solution (hB : IsPreBrownianReal B P) (L : ℝ≥0 → StrongDual ℝ W)
    (hL : ∀ t w, B t w = L t w) (hgen : IsWienerGenerated B) {G : W → ℝ}
    (hG : AEStronglyMeasurable G P) {C : ℝ} (hC : ∀ x, |G x| ≤ C) (U : Lp (Space P) 2 P) :
    timeDerivative hB L hL hgen (boundedSMul hG hC U) =
      boundedSMul (aestronglyMeasurable_comp_snd (ν := nonnegativeLebesgueMeasure) hG)
        (fun p ↦ hC p.2) (timeDerivative hB L hL hgen U) := by
  unfold timeDerivative timeDerivativeOfEq timeDerivativeOfFirstChaos
  simp only [LinearIsometry.coe_comp, Function.comp_apply]
  rw [compLpₗᵢ_boundedSMul, compLpₗᵢ_boundedSMul, fubiniLift_boundedSMul]
end Malliavin
