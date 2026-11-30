-- Prove2me | solution 2 for GlobalTheory.LocAzumaya.structMat_apply
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:28:02.315125+00:00
-- url     : https://prove2.me/submissions/07cb120b-84e4-4d73-9254-87e3c996daae

import Definitions.hex_67.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveIffIsUnitDet
import Mathlib
import Mathlib.Tactic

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
theorem _root_.solution (b : Basis ι A Λ) (k l i j : ι) :
    structMat b (k, l) (i, j) = b.repr (b i * b l * b j) k  := by
  unfold structMat
  rw [LinearMap.toMatrix_apply, Module.Basis.tensorProduct_apply]
  simp [Module.Basis.end, Module.Basis.linearMap, Module.Basis.map_repr, AlgHom.mulLeftRight_apply, LinearMap.toMatrix_apply]
  change (LinearMap.toMatrix b b ((AlgHom.mulLeftRight A Λ) (b i ⊗ₜ[A] MulOpposite.op (b j)))) k l = _
  rw [LinearMap.toMatrix_apply]
  simp [AlgHom.mulLeftRight_apply]
