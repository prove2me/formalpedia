-- Prove2me | solution 1 for Auto.standardBumpProperties_derivativeDecay
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:02:48.647846+00:00
-- url     : https://prove2.me/submissions/79e150b4-841a-4e62-baac-02d795e520bd

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_69.hex_9c.Thm_Auto_aux_standardBumpComplex_fourier_contDiff
public import Theorems.hex_cf.hex_e7.Thm_Auto_aux_standardBumpMultiplier_contDiff
public import Theorems.hex_8c.hex_40.Thm_Auto_aux_standardBumpMultiplier_iteratedDeriv_le_low
public import Theorems.hex_a1.hex_93.Thm_Auto_aux_standardBumpMultiplier_iteratedDeriv_le_high
public import Theorems.hex_39.hex_a5.Thm_Auto_aux_C_standardBumpPropertiesTilde_mono
public import Theorems.hex_33.hex_db.Thm_Auto_aux_standardBump_iteratedDeriv_decay_of_profile

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (m N : ℕ) (x : ℝ) :
    ‖iteratedDeriv m (fun y : ℝ => (standardBump y : ℂ)) x‖ ≤
      C_standardBumpProperties m N * bracketBump x ^ N := by
  apply aux_standardBump_iteratedDeriv_decay_of_profile m N
  · apply
      ((aux_standardBumpMultiplier_contDiff m).mul
        aux_standardBumpComplex_fourier_contDiff).of_le
    exact WithTop.coe_le_coe.mpr le_top
  · intro k hk ξ
    calc
      ‖iteratedDeriv k
          (fun u : ℝ => (2 * Real.pi * Complex.I * (u : ℂ)) ^ m *
            FourierTransform.fourier (fun y : ℝ => (standardBump y : ℂ)) u) ξ‖ ≤
          C_standardBumpPropertiesTilde m k := by
            by_cases hk' : k ≤ 2
            · exact aux_standardBumpMultiplier_iteratedDeriv_le_low m k hk' ξ
            · exact aux_standardBumpMultiplier_iteratedDeriv_le_high m k (by omega) ξ
      _ ≤ C_standardBumpPropertiesTilde m N :=
        aux_C_standardBumpPropertiesTilde_mono m k N hk
end Auto
