-- Prove2me | solution 1 for GlobalTheory.LocAzumaya.structMat_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:13:48.246134+00:00
-- url     : https://prove2.me/submissions/016c6d06-615f-4d21-a410-a84a2928643f

import Mathlib
import Definitions.hex_67.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveIffIsUnitDet
import Theorems.hex_38.hex_22.Thm_P2M_GlobalTheory_LocAzumaya_stdBasis_repr_apply__07011e106769

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Module
open GlobalTheory GlobalTheory.LocAzumaya
variable {A Λ : Type*} [CommRing A] [Ring Λ] [Algebra A Λ] {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.LocAzumaya
theorem _root_.solution (b : Basis ι A Λ) (k l i j : ι) :
    structMat b (k, l) (i, j) = b.repr (b i * b l * b j) k := by
  rw [structMat, LinearMap.toMatrix_apply]
  simp [Basis.end_repr_apply, Basis.tensorProduct_apply, LinearMap.toMatrix_apply, stdBasis_repr_apply']
end GlobalTheory.LocAzumaya
