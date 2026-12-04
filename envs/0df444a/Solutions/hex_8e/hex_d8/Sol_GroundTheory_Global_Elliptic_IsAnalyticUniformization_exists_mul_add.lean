-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.IsAnalyticUniformization.exists_mul_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:41:56.676293+00:00
-- url     : https://prove2.me/submissions/d35eae90-4c14-4bfc-b88f-f7b567ceca4c

import Mathlib
import Definitions.hex_fc.hex_ad.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformization
import Definitions.hex_db.hex_c1.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticUniformizationClassification
import Theorems.hex_8b.hex_99.Thm_GroundTheory_Global_Elliptic_IsAnalyticUniformization_meromorphic_ptX
import Theorems.hex_ca.hex_9c.Thm_GroundTheory_Global_Elliptic_IsAnalyticUniformization_meromorphic_ptY
import Theorems.hex_24.hex_9d.Thm_GroundTheory_Global_Elliptic_IsAnalyticUniformization_exists_omegaFun_eq_const
import Theorems.hex_25.hex_c6.Thm_GroundTheory_Global_Elliptic_IsAnalyticUniformization_eventually_ptY_ne_zero
import Theorems.hex_c4.hex_4d.Thm_GroundTheory_Global_Elliptic_IsAnalyticUniformization_eventually_equation
import Theorems.hex_84.hex_7d.Thm_GroundTheory_Global_Elliptic_IsAnalyticUniformization_not_eventually_ptX_eq_const
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_72.hex_15.Thm_GroundTheory_Global_Elliptic_affinePoint_add_constMap
import Theorems.hex_4a.hex_a3.Thm_GroundTheory_Global_Elliptic_exists_eq_algebraMap_of_germDeriv_eq_zero
import Theorems.hex_ab.hex_38.Thm_GroundTheory_Global_Elliptic_germDeriv_germ
import Theorems.hex_16.hex_4d.Thm_GroundTheory_Global_Elliptic_germ_eq_zero_iff
import Theorems.hex_56.hex_ba.Thm_GroundTheory_Global_Elliptic_nonempty_of_mem_codiscrete
import Theorems.hex_17.hex_44.Thm_GroundTheory_Global_Elliptic_omegaDeriv_D
import Theorems.hex_ae.hex_8d.Thm_GroundTheory_Global_Elliptic_omegaDeriv_affinePoint
import Theorems.hex_e9.hex_bd.Thm_GroundTheory_Global_Elliptic_torusEquivPoint_mk
import Theorems.hex_c5.hex_0b.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_one
import Theorems.hex_39.hex_45.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_two
import Theorems.hex_39.hex_aa.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_zero
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_9b.hex_69.Thm_P2M_GroundTheory_Global_Elliptic_latticeOfTau____29e4a99442e2
import Theorems.hex_03.hex_77.Thm_P2M_GroundTheory_Global_Elliptic_latticeOfTau____cd64e51b6620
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
attribute [local simp] GroundTheory.Global.Elliptic.weierstrassCoeff_one
attribute [local simp] GroundTheory.Global.Elliptic.weierstrassCoeff_two
attribute [local simp] GroundTheory.Global.Elliptic.weierstrassCoeff_zero
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] P2M_GroundTheory_Global_Elliptic_latticeOfTau____29e4a99442e2
attribute [local simp] P2M_GroundTheory_Global_Elliptic_latticeOfTau____cd64e51b6620



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Complex Filter Topology Set WeierstrassCurve GroundTheory.Arith.Abelian
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {L L' : PeriodPair} {g : ℂ →+ (weierstrassCurve L').toAffine.Point}
namespace GroundTheory.Global.Elliptic
namespace IsAnalyticUniformization
theorem _root_.solution (hg : IsAnalyticUniformization L.lattice g) :
    ∃ α c : ℂ, α ≠ 0 ∧
      (fun z ↦ ptX (g z)) =ᶠ[codiscrete ℂ] (fun z ↦ ℘[L'] (α * z + c)) ∧
      (fun z ↦ ptY (g z)) =ᶠ[codiscrete ℂ] (fun z ↦ ℘'[L'] (α * z + c) / 2) := by
  obtain ⟨α, hα⟩ := hg.exists_omegaFun_eq_const
  set X : ℂ → ℂ := fun z ↦ ptX (g z) with hXdef
  set Y : ℂ → ℂ := fun z ↦ ptY (g z) with hYdef
  have hXm : Meromorphic X := hg.meromorphic_ptX
  have hYm : Meromorphic Y := hg.meromorphic_ptY
  have hPn : ((weierstrassCurve L').baseChange MeroField).toAffine.Nonsingular (germ X) (germ Y) :=
    Affine.equation_iff_nonsingular.1 (equation_germ hXm hYm hg.eventually_equation)
  have hYne : germ Y ≠ 0 := by
    intro h
    rw [germ_eq_zero_iff hYm] at h
    obtain ⟨z, h1, h2⟩ := nonempty_of_mem_codiscrete (h.and hg.eventually_ptY_ne_zero)
    exact h2 h1
  have h2ne : (2 : MeroField) ≠ 0 := by
    rw [← map_ofNat (algebraMap ℂ MeroField) 2]
    exact (_root_.map_ne_zero _).2 two_ne_zero
  have h2Y : (2 : MeroField) * germ Y ≠ 0 := mul_ne_zero h2ne hYne
  have hderiv : germ (deriv X) = 2 * germ Y * algebraMap ℂ MeroField α := by
    have e : deriv X =ᶠ[codiscrete ℂ] fun z ↦ 2 * Y z * α := by
      filter_upwards [hα, hg.eventually_ptY_ne_zero] with z h1 h2
      simp only [omegaFun] at h1
      rw [div_eq_iff (mul_ne_zero two_ne_zero h2)] at h1
      rw [h1]
      ring
    have hm : Meromorphic fun z ↦ 2 * Y z * α := fun z ↦ by fun_prop
    rw [(germ_eq_germ_iff hXm.deriv hm).2 e,
      show (fun z ↦ 2 * Y z * α) = ((fun _ ↦ (2 : ℂ)) * Y) * fun _ ↦ α from rfl,
      germ_mul ((Meromorphic.const 2).mul hYm) (Meromorphic.const α),
      germ_mul (Meromorphic.const 2) hYm, germ_const, germ_const, map_ofNat]
  have hω : omegaDeriv (omegaAt (weierstrassCurve L') (.some _ _ hPn)) = algebraMap ℂ MeroField α := by
    obtain ⟨s₁, -⟩ := omegaAt_some_spec (weierstrassCurve L') hPn
    have e := congrArg omegaDeriv s₁
    rw [LinearMap.map_smul, omegaDeriv_D, germDeriv_germ hXm] at e
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃,
      weierstrassCurve_a₁, weierstrassCurve_a₃, map_zero, zero_mul, add_zero, smul_eq_mul] at e
    rw [hderiv] at e
    exact mul_left_cancel₀ h2Y e
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [map_zero, mul_zero] at hderiv
    rw [← germDeriv_germ hXm] at hderiv
    obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_germDeriv_eq_zero hderiv
    rw [← germ_const, germ_eq_germ_iff hXm (Meromorphic.const c)] at hc
    exact hg.not_eventually_ptX_eq_const c hc
  have hD : omegaDeriv (omegaAt (weierstrassCurve L')
      ((.some _ _ hPn : ((weierstrassCurve L').baseChange MeroField).toAffine.Point) -
        affinePoint L' α 0 hα0)) = 0 := by
    have h1 : omegaAt (weierstrassCurve L') ((.some _ _ hPn : ((weierstrassCurve L').baseChange
        MeroField).toAffine.Point) - affinePoint L' α 0 hα0) =
        omegaAt (weierstrassCurve L') (.some _ _ hPn) - omegaAt (weierstrassCurve L') (affinePoint L' α 0 hα0) :=
      map_sub (omegaHom (weierstrassCurve L')) _ _
    rw [h1, map_sub, hω, omegaDeriv_affinePoint, sub_self]
  obtain ⟨R, hR⟩ := exists_eq_constMap_of_omegaDeriv _ hD
  obtain ⟨c, rfl⟩ := toPoint_surjective (L := L') R
  have hP : (.some _ _ hPn : ((weierstrassCurve L').baseChange MeroField).toAffine.Point) =
      affinePoint L' α (0 + c) hα0 := by
    rw [← affinePoint_add_constMap, ← hR]
    abel
  rw [zero_add] at hP
  simp only [affinePoint, Affine.Point.some.injEq] at hP
  refine ⟨α, c, hα0, ?_, ?_⟩
  · exact (germ_eq_germ_iff hXm (meromorphic_weierstrassP_affine L' α c)).1 hP.1
  · exact (germ_eq_germ_iff hYm (meromorphic_derivWeierstrassP_half_affine L' α c)).1 hP.2
end IsAnalyticUniformization
end GroundTheory.Global.Elliptic
