-- Prove2me | solution 3 for GroundTheory.Automorphic.HermitianForm.ofGram_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:58:34.624607+00:00
-- url     : https://prove2.me/submissions/5bb5e11e-3831-44a9-a8c2-2edc9d7f9898

import Mathlib
import Definitions.hex_01.hex_e8.Def_GroundTheory_AutomorphicForms_HermitianHasse
import Definitions.hex_49.hex_8c.Def_GroundTheory_AutomorphicForms_HermitianClassification
import Definitions.hex_a1.hex_a6.Def_GroundTheory_AutomorphicForms_HermitianExistenceLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix
variable {F A : Type*} [Field F] [Field A] [Algebra F A] [Algebra.IsQuadraticExtension F A]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem solution (H : Matrix ι ι A) (hH : IsHermitianFor (conjHom F A) H)
    (hu : IsUnit H.det) (x y : ι → A) :
    (HermitianForm.ofGram H hH hu).toSesq x y = ∑ i, ∑ j, conj F A (x i) * H i j * y j := by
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
  | (try unfold HermitianForm.ofGram; try unfold toSesq; try unfold conj; first | rfl | simp_all | ring | omega | grind | aesop)
