-- Prove2me | solution 3 for GlobalTheory.MultilinearContraction.prodForm_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:09:41.335728+00:00
-- url     : https://prove2.me/submissions/f8894d29-6b32-4e6d-b4f3-2b4c2ef32c46

import Mathlib
import Definitions.hex_18.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ContractMultilinearApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct BigOperators
open GlobalTheory GlobalTheory.MultilinearContraction
variable {ι : Type*} [Fintype ι] {R : Type*} [CommSemiring R]
  {X : ι → Type*} [∀ i, AddCommMonoid (X i)] [∀ i, Module R (X i)]
theorem solution (φ : ∀ i, X i →ₗ[R] R) :
    prodForm φ = PiTensorProduct.lift (prodMultilinear φ) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold prodForm; try unfold PiTensorProduct.lift; try unfold prodMultilinear; first | rfl | simp_all | ring | omega | grind | aesop)
