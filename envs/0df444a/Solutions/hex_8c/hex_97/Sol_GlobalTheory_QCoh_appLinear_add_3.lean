-- Prove2me | solution 3 for GlobalTheory.QCoh.appLinear_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:17:24.955715+00:00
-- url     : https://prove2.me/submissions/beb04563-2460-400c-9442-22efffd50ca3

import Mathlib
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsQuasicoherentOfForallExistsAffine
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
universe w' w u
noncomputable section
open GlobalTheory GlobalTheory.QCoh
variable {X : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens}
theorem solution (φ ψ : M ⟶ N) (U : X.Opens) :
    appLinear (φ + ψ) U = appLinear φ U + appLinear ψ U := by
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
  | (try unfold appLinear; first | rfl | ring | abel | norm_num | simp_all | grind)
