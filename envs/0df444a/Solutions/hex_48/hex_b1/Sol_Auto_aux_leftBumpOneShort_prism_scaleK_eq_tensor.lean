-- Prove2me | solution 1 for Auto.aux_leftBumpOneShort_prism_scaleK_eq_tensor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:36:59.308999+00:00
-- url     : https://prove2.me/submissions/41a920e6-4147-44c0-ad70-b3846939471b

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_a5.hex_c5.Thm_Auto_aux_leftBumpOneShort_scaleK_eq_mToK_tensor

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
    (F : Fin (d + 1) → SchwartzMap (RealVector (d + 1)) ℝ) :
    prismBrascampLiebForm (d + 1) 1 (by omega) (by omega)
      (aux_leftBumpOneShort_scaleK s psi t) (fun i x => F i x) =
      t⁻¹ * prismForm (d + 1) 1 (by omega) (by omega)
        (fun y : RealVector 1 × RealVector 1 =>
          aux_mainAuxOne_windowSchwartz psi (s * t) (mul_pos hs ht) (y.1 0) *
            aux_mainAuxOne_windowSchwartz psi (s * t) (mul_pos hs ht) (y.2 0))
        (fun i x => F i x) := by
  rw [show aux_leftBumpOneShort_scaleK s psi t = fun z => t⁻¹ *
      mToK 1 (by omega)
        (fun y : RealVector 1 × RealVector 1 =>
          aux_mainAuxOne_windowSchwartz psi (s * t) (mul_pos hs ht) (y.1 0) *
            aux_mainAuxOne_windowSchwartz psi (s * t) (mul_pos hs ht) (y.2 0)) z by
      exact aux_leftBumpOneShort_scaleK_eq_mToK_tensor s hs psi t ht]
  unfold prismBrascampLiebForm prismForm
  simp only [mul_assoc]
  simp_rw [integral_const_mul]
  rfl
end Auto
