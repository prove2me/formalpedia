-- Prove2me | solution 1 for Auto.aux_leftBumpOneShort_thetaTilde_pair_logIntegral_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:39:31.989108+00:00
-- url     : https://prove2.me/submissions/dba030d5-de27-4241-a4e4-d7d47e51a8ae

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_5b.hex_ae.Thm_Auto_aux_leftBumpOneShort_pair_logIntegral_deriv_bound
public import Theorems.hex_bf.hex_5a.Thm_Auto_thetaTildeFourier_deriv_bound


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (b : windowBasedBumpFunctions) (m : ℕ) (hm : m < 3) (z : ℝ) :
    ‖iteratedDeriv m (fun x : ℝ => ∫ t : ℝ in Icc (1 : ℝ) 2,
      FourierTransform.fourier
        (fun y : ℝ => (windowBasedBumpFunctions.thetaTilde b y : ℂ)) (t * x) *
        FourierTransform.fourier
          (fun y : ℝ => (windowBasedBumpFunctions.thetaTilde b y : ℂ)) (-(t * x)) *
          ((t⁻¹ : ℝ) : ℂ)) z‖ ≤
      8 * ((2 : ℝ) ^ 14 * C_uniPair) ^ 2 := by
  exact aux_leftBumpOneShort_pair_logIntegral_deriv_bound
    (fun x : ℝ => FourierTransform.fourier
      (fun y : ℝ => (windowBasedBumpFunctions.thetaTilde b y : ℂ)) x)
    ((aux_leftBumpOneShort_thetaTildeFourier_contDiff b).of_le (by norm_num))
    ((2 : ℝ) ^ 14 * C_uniPair)
    (by norm_num [C_uniPair])
    (fun r hr x => thetaTildeFourier_deriv_bound b r (by omega) x)
    m hm z
end Auto
