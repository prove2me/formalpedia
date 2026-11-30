-- Prove2me | solution 2 for GroundTheory.Arith.Abelian.X_sub_X_mul_divDiff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:46:42.102649+00:00
-- url     : https://prove2.me/submissions/d7c82727-394b-4a6c-9a92-8efa3a21ff5b

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
import Theorems.hex_58.hex_4a.Thm_GroundTheory_Arith_Abelian_coeff_subst_X
import Theorems.hex_43.hex_64.Thm_GroundTheory_Arith_Abelian_coeff_divDiff
import Theorems.hex_16.hex_81.Thm_GroundTheory_Arith_Abelian_fin_two_eq_single_one_iff
import Theorems.hex_55.hex_fd.Thm_GroundTheory_Arith_Abelian_fin_two_eq_single_zero_iff
import Theorems.hex_37.hex_a5.Thm_GroundTheory_Arith_Abelian_single_le_fin_two_iff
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
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (f : PowerSeries R) :
    (MvPowerSeries.X 1 - MvPowerSeries.X 0) * divDiff f =
      PowerSeries.subst (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) f -
        PowerSeries.subst (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) f := by
  ext d
  rw [sub_mul, map_sub, map_sub, coeff_subst_X, coeff_subst_X, MvPowerSeries.X, MvPowerSeries.X,
    MvPowerSeries.coeff_monomial_mul, MvPowerSeries.coeff_monomial_mul]
  simp only [single_le_fin_two_iff, fin_two_eq_single_one_iff, fin_two_eq_single_zero_iff,
    coeff_divDiff, Finsupp.tsub_apply, one_mul]
  rcases Nat.eq_zero_or_pos (d 0) with h0 | h0 <;> rcases Nat.eq_zero_or_pos (d 1) with h1 | h1
  · simp [h0, h1]
  · simp [h0, h1.ne', Nat.one_le_iff_ne_zero.2 h1.ne']
  · simp [h1, h0.ne', Nat.one_le_iff_ne_zero.2 h0.ne']
  · simp [h0.ne', h1.ne', Nat.one_le_iff_ne_zero.2 h0.ne', Nat.one_le_iff_ne_zero.2 h1.ne']
    rw [show d 0 + (d 1 - 1) + 1 = d 0 - 1 + d 1 + 1 by omega, sub_self]
end GroundTheory.Arith.Abelian
