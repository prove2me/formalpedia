-- Prove2me | solution 3 for GroundTheory.Automorphic.matrixCoords_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:42:51.896159+00:00
-- url     : https://prove2.me/submissions/da33faa7-2585-40ae-9dba-005c4cf06840

import Mathlib
import Definitions.hex_30.hex_4a.Def_GroundTheory_AutomorphicForms_UnitaryGroupScheme
import Definitions.hex_84.hex_41.Def_GroundTheory_AutomorphicForms_UnitaryGroupEquations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Module Matrix TensorProduct
variable {F E : Type*} [Field F] [CommRing E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] (b : Basis κ F E)
variable (R : Type*) [CommRing R] [Algebra F R] {S : Type*} [CommRing S] [Algebra F S]
omit [Algebra.IsQuadraticExtension F E] [Fintype ι] [DecidableEq ι]
theorem solution (g : Matrix ι ι (R ⊗[F] E)) (i j : ι) (k : κ) :
    matrixCoords b R g (i, j, k) = (Algebra.TensorProduct.basis R b).repr (g i j) k := by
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
  | (try unfold matrixCoords; try unfold Algebra.TensorProduct.basis; try unfold repr; first | rfl | simp_all | ring | omega | grind | aesop)
