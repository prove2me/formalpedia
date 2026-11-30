-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.one_le_order_X_add_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:39:47.870659+00:00
-- url     : https://prove2.me/submissions/36828850-c5bf-4d80-8246-e709509af047

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open PowerSeries
noncomputable section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
variable {τ : Type*}
namespace GroundTheory.Arith.Abelian
theorem _root_.solution :
    (1 : ℕ∞) ≤ MvPowerSeries.order (MvPowerSeries.X 0 + MvPowerSeries.X 1 :
      MvPowerSeries (Fin 2) R) :=
  MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.2 (by simp)
end GroundTheory.Arith.Abelian
