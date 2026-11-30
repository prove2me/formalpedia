-- Prove2me | solution 1 for Auto.aux_mainBumpOneLongOne_psi_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:29:03.254853+00:00
-- url     : https://prove2.me/submissions/6502392c-3bbe-4325-ab54-cf04db1c325b

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_49.hex_e7.Thm_Auto_aux_mainBumpOneLongOne_window_profile_smooth
public import Theorems.hex_70.hex_bb.Thm_Auto_aux_mainBumpOneLongOne_window_profile_deriv_bound
public import Theorems.hex_c3.hex_b4.Thm_Auto_aux_mainBumpOneLongOne_psi_fourier

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (phi0 phi1 : SchwartzMap ℝ ℝ)
    (hpair : uniPair phi0 phi1) :
    aux_mainAuxiliaryHypotheses (aux_mainBumpOneLongOne_psi phi0 phi1) := by
  rcases hpair with ⟨h0, h1, hpair⟩
  constructor
  · intro xi hxi
    have hne := Function.mem_support.mp hxi
    rw [aux_mainBumpOneLongOne_psi_fourier] at hne
    have hdiff :
        FourierTransform.fourier (fun x : ℝ => (phi0 x : ℂ)) xi -
          FourierTransform.fourier (fun x : ℝ => (phi1 x : ℂ)) xi ≠ 0 :=
      (mul_ne_zero_iff.mp hne).2
    rw [Auto.aux_annulusOne]
    constructor
    · by_contra hnot
      push Not at hnot
      have hsmall : |xi| < 1 / 4 := by
        norm_num at hnot ⊢
        exact hnot
      have hmid : xi ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
        rw [mem_Icc]
        rw [abs_lt] at hsmall
        constructor <;> linarith [hsmall.1, hsmall.2]
      rw [h0.2.2.2.1 xi hmid, h1.2.2.2.1 xi hmid] at hdiff
      norm_num at hdiff
    · by_contra hnot
      push Not at hnot
      have hlarge : 4 < |xi| := by
        norm_num at hnot ⊢
        exact hnot
      have hout : xi ∉ Set.Icc (-1 : ℝ) 1 := by
        intro hmem
        have habs : |xi| ≤ 1 := abs_le.mpr hmem
        linarith
      have hzero0 : FourierTransform.fourier (fun x : ℝ => (phi0 x : ℂ)) xi = 0 := by
        apply Function.notMem_support.mp
        intro hsupp
        exact hout (h0.2.2.1 hsupp)
      have hzero1 : FourierTransform.fourier (fun x : ℝ => (phi1 x : ℂ)) xi = 0 := by
        apply Function.notMem_support.mp
        intro hsupp
        exact hout (h1.2.2.1 hsupp)
      rw [hzero0, hzero1] at hdiff
      exact hdiff (sub_self 0)
  · intro m hm xi
    let F0 : ℝ → ℂ := FourierTransform.fourier (fun x : ℝ => (phi0 x : ℂ))
    let F1 : ℝ → ℂ := FourierTransform.fourier (fun x : ℝ => (phi1 x : ℂ))
    have hF0 : ContDiff ℝ m F0 :=
      (aux_mainBumpOneLongOne_window_profile_smooth phi0).of_le
        (show (m : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) by
          exact WithTop.coe_le_coe.mpr le_top)
    have hF1 : ContDiff ℝ m F1 :=
      (aux_mainBumpOneLongOne_window_profile_smooth phi1).of_le
        (show (m : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) by
          exact WithTop.coe_le_coe.mpr le_top)
    have h0bound : ‖iteratedDeriv m F0 xi‖ ≤ C_uniPair :=
      aux_mainBumpOneLongOne_window_profile_deriv_bound C_uniPair N_uniPair phi0 h0 m
        (by simpa [N_uniPair] using Nat.le_of_lt hm) xi
    have h1bound : ‖iteratedDeriv m F1 xi‖ ≤ C_uniPair :=
      aux_mainBumpOneLongOne_window_profile_deriv_bound C_uniPair N_uniPair phi1 h1 m
        (by simpa [N_uniPair] using Nat.le_of_lt hm) xi
    have hformula :
        (fun z : ℝ => FourierTransform.fourier
          (fun x : ℝ => (aux_mainBumpOneLongOne_psi phi0 phi1 x : ℂ)) z) =
          fun z => (((2 * C_uniPair)⁻¹ : ℝ) : ℂ) * (F0 z - F1 z) := by
      funext z
      exact aux_mainBumpOneLongOne_psi_fourier phi0 phi1 z
    change ‖iteratedDeriv m
      (fun z : ℝ => FourierTransform.fourier
        (fun x : ℝ => (aux_mainBumpOneLongOne_psi phi0 phi1 x : ℂ)) z) xi‖ ≤ 1
    rw [hformula, iteratedDeriv_const_mul_field]
    change ‖(((2 * C_uniPair)⁻¹ : ℝ) : ℂ) * iteratedDeriv m (F0 - F1) xi‖ ≤ 1
    rw [iteratedDeriv_sub hF0.contDiffAt hF1.contDiffAt]
    calc
      ‖(((2 * C_uniPair)⁻¹ : ℝ) : ℂ) *
          (iteratedDeriv m F0 xi - iteratedDeriv m F1 xi)‖ ≤
          ‖(((2 * C_uniPair)⁻¹ : ℝ) : ℂ)‖ *
            (‖iteratedDeriv m F0 xi‖ + ‖iteratedDeriv m F1 xi‖) := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
      _ ≤ ‖(((2 * C_uniPair)⁻¹ : ℝ) : ℂ)‖ * (C_uniPair + C_uniPair) := by
        gcongr
      _ = 1 := by norm_num [C_uniPair]
end Auto
