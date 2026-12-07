-- Prove2me | solution 2 for GroundTheory.Automorphic.ContragredientTranspose.ellQ_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:29:03.06484+00:00
-- url     : https://prove2.me/submissions/b8992c81-2a9c-4492-b91d-cbd0bbb36acb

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
