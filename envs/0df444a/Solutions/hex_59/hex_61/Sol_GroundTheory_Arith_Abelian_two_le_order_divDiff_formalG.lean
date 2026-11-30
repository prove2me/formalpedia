-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.two_le_order_divDiff_formalG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:23:55.261464+00:00
-- url     : https://prove2.me/submissions/19960dd4-dee5-41a6-ac54-e2c31ff2eb07

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup
import Theorems.hex_d0.hex_dc.Thm_GroundTheory_Arith_Abelian_constantCoeff_formalV
import Theorems.hex_43.hex_64.Thm_GroundTheory_Arith_Abelian_coeff_divDiff
import Theorems.hex_03.hex_88.Thm_GroundTheory_Arith_Abelian_constantCoeff_divDiff
import Theorems.hex_f1.hex_02.Thm_GroundTheory_Arith_Abelian_degree_fin_two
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
theorem _root_.solution :
    (2 : ℕ∞) ≤ MvPowerSeries.order (divDiff (formalG W) -
      (MvPowerSeries.C 1 * MvPowerSeries.X 0 + MvPowerSeries.C 1 * MvPowerSeries.X 1)) := by
  refine MvPowerSeries.nat_le_order fun d hd => ?_
  have hd2 : d 0 + d 1 < 2 := by rw [degree_fin_two] at hd; exact_mod_cast hd
  obtain ⟨p, q, rfl⟩ : ∃ p q : ℕ, d = Finsupp.single 0 p + Finsupp.single 1 q :=
    ⟨d 0, d 1, by ext i; fin_cases i <;> simp⟩
  have h01 : (Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
    intro h
    have := congrArg (fun d => d 0) h
    simp at this
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, ne_eq, zero_ne_one,
    not_false_eq_true, Finsupp.single_eq_of_ne, add_zero, one_ne_zero, zero_add] at hd2
  have hp : p < 2 := by omega
  have hq : q < 2 := by omega
  interval_cases p <;> interval_cases q <;>
    simp_all [coeff_divDiff, constantCoeff_divDiff, formalG, PowerSeries.coeff_X_pow_mul', MvPowerSeries.coeff_X,
      constantCoeff_formalV, Ne.symm h01]
end GroundTheory.Arith.Abelian
