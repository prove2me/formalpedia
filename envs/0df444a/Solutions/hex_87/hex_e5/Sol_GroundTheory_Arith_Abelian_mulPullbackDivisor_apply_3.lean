-- Prove2me | solution 3 for GroundTheory.Arith.Abelian.mulPullbackDivisor_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:08:47.661165+00:00
-- url     : https://prove2.me/submissions/d901c57e-de18-48af-bdd3-87e1f861bc7c

import Mathlib
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Definitions.hex_ca.hex_7c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPic
import Definitions.hex_95.hex_59.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain WithZero
universe u
variable {F : Type u} [Field F] [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]
variable [IsAlgClosed F]
theorem solution {n : ℤ} (hn : (n : F) ≠ 0) (D : CurveDivisor W)
    (P : W.toAffine.Point) : mulPullbackDivisor W hn D P = D (n • P) := by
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
  | (try unfold mulPullbackDivisor; first | rfl | simp_all | ring | omega | grind | aesop)
