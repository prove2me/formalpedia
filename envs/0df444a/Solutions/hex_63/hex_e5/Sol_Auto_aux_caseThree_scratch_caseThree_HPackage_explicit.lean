-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_caseThree_HPackage_explicit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:32:18.453876+00:00
-- url     : https://prove2.me/submissions/0df98d5b-7d25-4187-90a6-0d2ee360d08f

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_88.hex_73.Thm_Auto_aux_sMultiplierScale_spaced
public import Theorems.hex_46.hex_05.Thm_Auto_aux_sMultiplier_eq_diagonalSquareRoot
public import Theorems.hex_0b.hex_35.Thm_Auto_aux_sMultiplier_bound_orientation_zero_of_diagonal
public import Theorems.hex_19.hex_e0.Thm_Auto_aux_sMultiplier_bound_orientation_one_of_diagonal
public import Theorems.hex_92.hex_2b.Thm_Auto_aux_hKernelGaussianBound_orientation_zero_of_sBounds
public import Theorems.hex_6b.hex_1f.Thm_Auto_aux_hKernelGaussianBound_orientation_one_of_sBounds
public import Theorems.hex_56.hex_98.Thm_Auto_diagonalSquareRoot_bound


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseThree
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
namespace Auto.aux_caseThree
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) :
    aux_HKernelGaussianBound γ i (aux_hKernelGaussianMultiset γ i) := by
  by_cases h : γ.orientation i = 0
  · apply aux_hKernelGaussianBound_orientation_zero_of_sBounds γ i h
    intro j x
    apply aux_sMultiplier_bound_orientation_zero_of_diagonal γ i j h
    intro y
    rw [aux_sMultiplier_eq_diagonalSquareRoot]
    have hsp := aux_sMultiplierScale_spaced γ i (j - 1)
    apply diagonalSquareRoot_bound 2 (by norm_num)
    · linarith [hsp.1]
    · convert hsp.2 using 1; ring_nf
  · apply aux_hKernelGaussianBound_orientation_one_of_sBounds γ i h
    intro j x
    apply aux_sMultiplier_bound_orientation_one_of_diagonal γ i j h
    intro y
    rw [aux_sMultiplier_eq_diagonalSquareRoot]
    have hsp := aux_sMultiplierScale_spaced γ i (j - 1)
    apply diagonalSquareRoot_bound 2 (by norm_num)
    · linarith [hsp.1]
    · convert hsp.2 using 1; ring_nf
end Auto.aux_caseThree
