-- Prove2me | solution 1 for Auto.thetaPrimitive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:20:48.079153+00:00
-- url     : https://prove2.me/submissions/f539e7d2-2311-401f-9a50-ffd9aae28997

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_7e.hex_bd.Thm_Auto_aux_thetaPrimitive_tilde_fourier_support
public import Theorems.hex_37.hex_2d.Thm_Auto_aux_thetaPrimitive_T_tilde_fourier_support
public import Theorems.hex_8d.hex_8d.Thm_Auto_aux_thetaPrimitive_frequencyAnnulus_subset_annulusOne
public import Theorems.hex_8f.hex_c3.Thm_Auto_aux_thetaPrimitive_tilde_decay_N
public import Theorems.hex_ef.hex_32.Thm_Auto_aux_thetaPrimitive_T_tilde_decay_N

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) (N : ℕ)
    (hN_two : 2 ≤ N) (hN_uni : N < N_uniPair) :
    (Function.support (FourierTransform.fourier
      (fun x : ℝ ↦ (windowBasedBumpFunctions.thetaTilde b x : ℂ))) ⊆ aux_frequencyAnnulus ∧
      aux_frequencyAnnulus ⊆ aux_sd_annulusOne 1 ((2 : ℝ) ^ 2)) ∧
    (Function.support (FourierTransform.fourier
      (fun x : ℝ ↦ (aux_sd_T (windowBasedBumpFunctions.thetaTilde b) x : ℂ))) ⊆
        aux_frequencyAnnulus ∧
      aux_frequencyAnnulus ⊆ aux_sd_annulusOne 1 ((2 : ℝ) ^ 2)) ∧
    (∀ u : ℝ, |windowBasedBumpFunctions.thetaTilde b u| ≤
      C_thetaPrimitive N * bracketBump u ^ N) ∧
    ∀ u : ℝ, |aux_sd_T (windowBasedBumpFunctions.thetaTilde b) u| ≤
      C_thetaPrimitive N * bracketBump u ^ N := by
  exact ⟨⟨aux_thetaPrimitive_tilde_fourier_support b,
      aux_thetaPrimitive_frequencyAnnulus_subset_annulusOne⟩,
    ⟨aux_thetaPrimitive_T_tilde_fourier_support b,
      aux_thetaPrimitive_frequencyAnnulus_subset_annulusOne⟩,
    aux_thetaPrimitive_tilde_decay_N b N hN_two hN_uni,
    aux_thetaPrimitive_T_tilde_decay_N b N hN_two hN_uni⟩
end Auto
