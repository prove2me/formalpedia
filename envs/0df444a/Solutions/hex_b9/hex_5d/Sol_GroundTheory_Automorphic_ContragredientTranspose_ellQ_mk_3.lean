-- Prove2me | solution 3 for GroundTheory.Automorphic.ContragredientTranspose.ellQ_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:38:39.401971+00:00
-- url     : https://prove2.me/submissions/eedf1cc8-c40f-434b-9099-f428fd4ab3fa

import Mathlib
import Definitions.hex_90.hex_e1.Def_GroundTheory_AutomorphicForms_ContragredientTranspose_MatrixSimilarity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ContragredientTranspose
open Polynomial
variable {F : Type*} [Field F]
variable {q : F[X]} (hq : q ≠ 0)
theorem solution (f : F[X]) : ellQ q hq (Submodule.Quotient.mk f) = lcoeffMod q f := by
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
  | (try unfold ellQ; try unfold Submodule.Quotient.mk; try unfold lcoeffMod; first | rfl | ring | abel | norm_num | simp_all | grind)
