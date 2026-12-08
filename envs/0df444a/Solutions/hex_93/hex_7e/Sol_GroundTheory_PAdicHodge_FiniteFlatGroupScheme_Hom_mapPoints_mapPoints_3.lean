-- Prove2me | solution 3 for GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_mapPoints
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:43:30.861009+00:00
-- url     : https://prove2.me/submissions/444010de-ecd2-49ac-9e57-361c2e81eec7

import Mathlib
import Definitions.hex_ba.hex_7b.Def_GroundTheory_PAdicHodge_FiniteFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
noncomputable section
open Coalgebra Bialgebra HopfAlgebra WithConv CategoryTheory Algebra.TensorProduct
universe u v w w'
open GroundTheory.PAdicHodge.FiniteFlatGroupScheme
attribute [instance] commRing hopfAlgebra isCocomm finite projective
variable {R : Type u} [CommRing R]
variable (G : FiniteFlatGroupScheme.{u, v} R)
variable {A : Type w} {B : Type w'} {C : Type*} [CommRing A] [Algebra R A] [CommRing B]
  [Algebra R B] [CommRing C] [Algebra R C]
theorem solution {G G' : FiniteFlatGroupScheme.{u, v} R} (φ : G ⟶ G')
    (f : A →ₐ[R] B) (x : G.Points A) :
    φ.mapPoints B (G.mapPoints f x) = G'.mapPoints f (φ.mapPoints A x) := by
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
  | (try unfold mapPoints; try unfold G.mapPoints; try unfold G'.mapPoints; first | rfl | ring | abel | norm_num | simp_all | grind)
