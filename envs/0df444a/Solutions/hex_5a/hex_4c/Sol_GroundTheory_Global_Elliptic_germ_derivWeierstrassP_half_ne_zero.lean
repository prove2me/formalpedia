-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.germ_derivWeierstrassP_half_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:52:01.176038+00:00
-- url     : https://prove2.me/submissions/224801e5-46a4-42ea-890e-3fe3eccf51f2

import Mathlib
import Definitions.hex_51.hex_e6.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicIndependent
import Definitions.hex_27.hex_21.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicUnivAdd
import Definitions.hex_5a.hex_17.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstant
import Definitions.hex_46.hex_6a.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualWeil
import Definitions.hex_a8.hex_c1.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicIsogeny
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_e9.hex_bd.Thm_GroundTheory_Global_Elliptic_torusEquivPoint_mk
import Theorems.hex_77.hex_92.Thm_GroundTheory_Global_Elliptic_transcendental_germ_weierstrassP_affine
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply
attribute [local simp] GroundTheory.Global.Elliptic.torusEquivPoint_mk
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



set_option autoImplicit false
open Filter Topology Set Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian KaehlerDifferential
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable (L₁ L₂ : PeriodPair)
variable {L₁ L₂}
namespace GroundTheory.Global.Elliptic
theorem _root_.solution (L : PeriodPair) (t s : ℂ) (ht : t ≠ 0) :
    (germ fun z ↦ ℘'[L] (t * z + s) / 2) ≠ 0 := by
  intro h
  have e := (equation_iff _ _).1 (equation_affine L t s ht)
  rw [h] at e
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
    weierstrassCurve_a₁, weierstrassCurve_a₂, weierstrassCurve_a₃, weierstrassCurve_a₄,
    weierstrassCurve_a₆, map_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero] at e
  apply transcendental_germ_weierstrassP_affine L t s ht
  refine ⟨X ^ 3 + C (-(L.g₂ / 4)) * X + C (-(L.g₃ / 4)), ?_, ?_⟩
  · apply_fun (fun p ↦ p.coeff 3)
    simp
  · simp only [map_add, map_pow, aeval_X, map_mul, aeval_C]
    linear_combination -e
end GroundTheory.Global.Elliptic
