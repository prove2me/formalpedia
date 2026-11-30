-- Prove2me | solution 1 for Auto.aux_leftBumpOneShort_energy_eq_scaleK_prism
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:38:53.910846+00:00
-- url     : https://prove2.me/submissions/0056c226-911f-44c4-9c46-3cde06267464

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_b5.hex_18.Thm_Auto_aux_mainAuxOne_twistedAverage_window
public import Theorems.hex_48.hex_b1.Thm_Auto_aux_leftBumpOneShort_prism_scaleK_eq_tensor
public import Theorems.hex_fa.hex_0e.Thm_Auto_aToLambda_transformed


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (d : ℕ) (s : ℝ) (hs : 0 < s) (psi : SchwartzMap ℝ ℝ) (t : ℝ) (ht : 0 < t)
    (f : Fin (d + 1) → SchwartzMap (EuclideanSpace ℝ (Fin (d + 1))) ℝ) :
    ENNReal.ofReal t⁻¹ *
      eLpNorm (twistedAverageAtScale (s * t) (fun x => psi x)
        (fun i x => f i x)) 2 volume ^ 2 =
      ENNReal.ofReal
        (prismBrascampLiebForm (d + 1) 1 (by omega) (by omega)
          (aux_leftBumpOneShort_scaleK s psi t)
          (fun i x => Auto.aux_aToLambda.transformedFunctions f i x)) := by
  rw [← aux_mainAuxOne_twistedAverage_window psi (s * t) (mul_pos hs ht)]
  rw [aToLambda_transformed]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ht.le)]
  congr 1
  exact (aux_leftBumpOneShort_prism_scaleK_eq_tensor d s hs psi t ht
    (Auto.aux_aToLambda.transformedFunctions f)).symm
end Auto
