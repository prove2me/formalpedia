-- Prove2me | solution 3 for GlobalTheory.AffineQuotient.specHom_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:12:30.527685+00:00
-- url     : https://prove2.me/submissions/7c6d52ca-4b8c-48d1-a65a-d84d941917d6

import Mathlib
import Definitions.hex_2a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SpecHomCompCoaction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open TensorProduct Algebra.TensorProduct
open GlobalTheory GlobalTheory.AffineQuotient
set_option backward.isDefEq.respectTransparency false
variable {R : Type} [CommRing R]
variable {S T T' : Type} [CommRing S] [CommRing T] [CommRing T'] [Algebra R S] [Algebra R T]
  [Algebra R T']
theorem solution (φ : S →ₐ[R] T) :
    (specHom φ).left = Spec.map (CommRingCat.ofHom φ.toRingHom) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold specHom; try unfold left; try unfold Spec.map; first | rfl | ring | abel | norm_num | simp_all | grind)
