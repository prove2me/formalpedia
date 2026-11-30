-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.coeff_subst_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:16:48.377663+00:00
-- url     : https://prove2.me/submissions/d191f341-409f-489e-94ce-f30517864ad8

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
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {σ : Type*} [DecidableEq σ] (i : σ) (f : PowerSeries R) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (PowerSeries.subst (MvPowerSeries.X i : MvPowerSeries σ R) f) =
      if d = Finsupp.single i (d i) then PowerSeries.coeff (d i) f else 0 := by
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.X i)]
  simp_rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [finsum_eq_single _ (d i)]
  intro n hn
  rw [if_neg]
  rintro rfl
  simp at hn
end GroundTheory.Arith.Abelian
