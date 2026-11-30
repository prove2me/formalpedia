-- Prove2me | solution 1 for Auto.aux_aToLambda.globalChange_involutive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:20:59.138993+00:00
-- url     : https://prove2.me/submissions/6f28f380-928a-423c-aafd-72bd23e0c99d

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Theorems.hex_27.hex_4d.Thm_Auto_aux_aToLambda_coordinateSum_neg

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
open Auto.aux_aToLambda
variable {n : ℕ}
namespace Auto.aux_aToLambda
theorem _root_.solution (d : ℕ)
    (q : RealVector (d + 1) × (ℝ × ℝ)) :
    globalChange d (globalChange d q) = q := by
  rcases q with ⟨x, r, s⟩
  apply Prod.ext
  · simp [globalChange]
  · apply Prod.ext <;> simp [globalChange, coordinateSum_neg]
end Auto.aux_aToLambda
