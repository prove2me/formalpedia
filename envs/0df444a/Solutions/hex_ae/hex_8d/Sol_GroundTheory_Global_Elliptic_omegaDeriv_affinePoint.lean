-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.omegaDeriv_affinePoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:05:46.215478+00:00
-- url     : https://prove2.me/submissions/808585f2-555f-4f30-b0c0-f176ccc3e0f2

import Mathlib
import Definitions.hex_51.hex_e6.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicIndependent
import Definitions.hex_27.hex_21.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicUnivAdd
import Definitions.hex_5a.hex_17.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstant
import Definitions.hex_46.hex_6a.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualWeil
import Definitions.hex_a8.hex_c1.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicIsogeny
import Theorems.hex_17.hex_44.Thm_GroundTheory_Global_Elliptic_omegaDeriv_D
import Theorems.hex_1c.hex_22.Thm_GroundTheory_Global_Elliptic_two_mul_germ_half
import Theorems.hex_5a.hex_4c.Thm_GroundTheory_Global_Elliptic_germ_derivWeierstrassP_half_ne_zero
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_ab.hex_38.Thm_GroundTheory_Global_Elliptic_germDeriv_germ
import Theorems.hex_7e.hex_d5.Thm_GroundTheory_Global_Elliptic_hasDerivAt_weierstrassP
import Theorems.hex_e9.hex_bd.Thm_GroundTheory_Global_Elliptic_torusEquivPoint_mk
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
    omegaDeriv (omegaAt (weierstrassCurve L) (affinePoint L t s ht)) = algebraMap ℂ MeroField t := by
  obtain ⟨s₁, -⟩ := omegaAt_some_spec (weierstrassCurve L)
    (equation_iff_nonsingular.1 (equation_affine L t s ht))
  have e := congrArg omegaDeriv s₁
  rw [LinearMap.map_smul, omegaDeriv_D, germDeriv_germ (meromorphic_weierstrassP_affine L t s)] at e
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃,
    weierstrassCurve_a₁, weierstrassCurve_a₃, map_zero, zero_mul, add_zero, smul_eq_mul] at e
  have hd : deriv (fun z ↦ ℘[L] (t * z + s)) =ᶠ[codiscrete ℂ] fun z ↦ t * ℘'[L] (t * z + s) := by
    filter_upwards [eventually_affine (eventually_notMem_lattice L) ht s] with z hz
    have h1 := (hasDerivAt_weierstrassP hz).comp z (((hasDerivAt_id' z).const_mul t).add_const s)
    rw [mul_one] at h1
    rw [show (fun z ↦ ℘[L] (t * z + s)) = ℘[L] ∘ fun x ↦ t * x + s from rfl, h1.deriv, mul_comm]
  have md : Meromorphic fun z ↦ t * ℘'[L] (t * z + s) := fun x ↦
    (MeromorphicAt.const t x).mul (meromorphic_comp_affine L.meromorphic_derivWeierstrassP t s x)
  rw [germ_congr (meromorphic_weierstrassP_affine L t s).deriv hd,
    show (fun z ↦ t * ℘'[L] (t * z + s)) = (fun _ ↦ t) * fun z ↦ ℘'[L] (t * z + s) from rfl,
    germ_mul (Meromorphic.const t) (meromorphic_comp_affine L.meromorphic_derivWeierstrassP t s),
    germ_const, ← two_mul_germ_half (meromorphic_comp_affine L.meromorphic_derivWeierstrassP t s)] at e
  have hy := germ_derivWeierstrassP_half_ne_zero L t s ht
  have h2 : (2 : MeroField) * germ (fun z ↦ ℘'[L] (t * z + s) / 2) ≠ 0 := by
    refine mul_ne_zero ?_ hy
    rw [← map_ofNat (algebraMap ℂ MeroField) 2]
    exact (_root_.map_ne_zero _).2 two_ne_zero
  apply mul_left_cancel₀ h2
  exact e.trans (mul_comm _ _)
end GroundTheory.Global.Elliptic
