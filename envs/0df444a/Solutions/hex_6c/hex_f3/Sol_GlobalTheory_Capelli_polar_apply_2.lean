-- Prove2me | solution 2 for GlobalTheory.Capelli.polar_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:51:49.454061+00:00
-- url     : https://prove2.me/submissions/0c47be52-3b1e-4794-988e-29da6990585e

import Mathlib
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CommuteRowOpRightMixedOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open GlobalTheory GlobalTheory.Capelli
variable {K σ : Type*} [CommRing K]
theorem solution (u v : σ) (P : MvPolynomial σ K) :
    polar K u v P = X u * pderiv v P := by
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
  | (try unfold polar; try unfold pderiv; first | rfl | simp_all | ring | omega | grind | aesop)
