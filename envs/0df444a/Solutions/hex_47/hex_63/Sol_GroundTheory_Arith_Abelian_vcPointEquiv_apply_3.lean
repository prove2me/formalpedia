-- Prove2me | solution 3 for GroundTheory.Arith.Abelian.vcPointEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:09:00.46949+00:00
-- url     : https://prove2.me/submissions/fe37b098-6266-4842-b45a-344f779d3d78

import Mathlib
import Definitions.hex_af.hex_ad.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupReduction
import Definitions.hex_66.hex_07.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_SlopeVcCountableNeighbourhoods
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
variable {F : Type*} [Field F] (C : VariableChange F)
variable (W : WeierstrassCurve F)
variable {W}
theorem solution [DecidableEq F] {W₂ : WeierstrassCurve F} (h : C • W = W₂)
    (P : W.toAffine.Point) : vcPointEquiv C h P = vcPoint C h P := by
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
  | (try unfold vcPointEquiv; try unfold vcPoint; first | rfl | simp_all | ring | omega | grind | aesop)
