-- Prove2me | solution 1 for Auto.gaussDominationConstant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:12:15.78066+00:00
-- url     : https://prove2.me/submissions/c47bce3a-8878-43cf-8a21-e263d7a6eeaa

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_38.hex_16.Thm_Auto_aux_gaussDominationCase1_lt_two_pow_117
public import Theorems.hex_49.hex_08.Thm_Auto_aux_gaussDominationCase2_lt_two_pow_153
public import Theorems.hex_24.hex_86.Thm_Auto_aux_gaussDominationCase3_lt_two_pow_110
public import Theorems.hex_24.hex_97.Thm_Auto_aux_gaussDominationCaseConstants_le_combined

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution :
    C_gaussDominationCase1 < (2 : ℝ) ^ (117 : ℕ) ∧
      C_gaussDominationCase2 < (2 : ℝ) ^ (153 : ℕ) ∧
      C_gaussDominationCase3 < (2 : ℝ) ^ (110 : ℕ) ∧
      max C_gaussDominationCase1
          (max C_gaussDominationCase2 C_gaussDominationCase3) ≤
        C_gaussianDominationCombined := by
  exact ⟨aux_gaussDominationCase1_lt_two_pow_117,
    aux_gaussDominationCase2_lt_two_pow_153,
    aux_gaussDominationCase3_lt_two_pow_110,
    aux_gaussDominationCaseConstants_le_combined⟩
end Auto
