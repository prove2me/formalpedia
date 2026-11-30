-- Prove2me | solution 1 for Auto.hKernelDerivativeEstimateGaussianDomination
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:42:00.141404+00:00
-- url     : https://prove2.me/submissions/8836b60c-eac4-4325-837a-a6b0145a1c33

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_88.hex_73.Thm_Auto_aux_sMultiplierScale_spaced
public import Theorems.hex_46.hex_05.Thm_Auto_aux_sMultiplier_eq_diagonalSquareRoot
public import Theorems.hex_ad.hex_1c.Thm_Auto_aux_deriv_sMultiplier_eq_diagonalSquareRoot
public import Theorems.hex_0b.hex_35.Thm_Auto_aux_sMultiplier_bound_orientation_zero_of_diagonal
public import Theorems.hex_19.hex_e0.Thm_Auto_aux_sMultiplier_bound_orientation_one_of_diagonal
public import Theorems.hex_8a.hex_df.Thm_Auto_aux_deriv_sMultiplier_bound_orientation_zero_of_diagonal
public import Theorems.hex_b4.hex_9f.Thm_Auto_aux_deriv_sMultiplier_bound_orientation_one_of_diagonal
public import Theorems.hex_80.hex_16.Thm_Auto_aux_hKernelDerivativeGaussianBound_orientation_zero_of_sBounds
public import Theorems.hex_80.hex_0d.Thm_Auto_aux_hKernelDerivativeGaussianBound_orientation_one_of_sBounds
public import Theorems.hex_37.hex_c9.Thm_Auto_derivativeDiagonalSquareRoot_bound
public import Theorems.hex_56.hex_98.Thm_Auto_diagonalSquareRoot_bound


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) :
    ∃ P : Multiset (SequencePair × Fin 2), aux_HKernelDerivativeGaussianBound γ i P := by
  refine ⟨aux_hKernelGaussianMultiset γ i, ?_⟩
  by_cases h : γ.orientation i = 0
  · apply aux_hKernelDerivativeGaussianBound_orientation_zero_of_sBounds γ i h
    · intro j x
      apply aux_sMultiplier_bound_orientation_zero_of_diagonal γ i j h
      intro y
      rw [aux_sMultiplier_eq_diagonalSquareRoot]
      have hsp := aux_sMultiplierScale_spaced γ i (j - 1)
      apply diagonalSquareRoot_bound 2 (by norm_num)
      · linarith [hsp.1]
      · convert hsp.2 using 1; ring_nf
    · intro j x
      apply aux_deriv_sMultiplier_bound_orientation_zero_of_diagonal γ i j h
      intro y
      rw [aux_deriv_sMultiplier_eq_diagonalSquareRoot]
      have hsp := aux_sMultiplierScale_spaced γ i (j - 1)
      apply derivativeDiagonalSquareRoot_bound 2 (by norm_num)
      · linarith [hsp.1]
      · convert hsp.2 using 1; ring_nf
  · apply aux_hKernelDerivativeGaussianBound_orientation_one_of_sBounds γ i h
    · intro j x
      apply aux_sMultiplier_bound_orientation_one_of_diagonal γ i j h
      intro y
      rw [aux_sMultiplier_eq_diagonalSquareRoot]
      have hsp := aux_sMultiplierScale_spaced γ i (j - 1)
      apply diagonalSquareRoot_bound 2 (by norm_num)
      · linarith [hsp.1]
      · convert hsp.2 using 1; ring_nf
    · intro j x
      apply aux_deriv_sMultiplier_bound_orientation_one_of_diagonal γ i j h
      intro y
      rw [aux_deriv_sMultiplier_eq_diagonalSquareRoot]
      have hsp := aux_sMultiplierScale_spaced γ i (j - 1)
      apply derivativeDiagonalSquareRoot_bound 2 (by norm_num)
      · linarith [hsp.1]
      · convert hsp.2 using 1; ring_nf
end Auto
