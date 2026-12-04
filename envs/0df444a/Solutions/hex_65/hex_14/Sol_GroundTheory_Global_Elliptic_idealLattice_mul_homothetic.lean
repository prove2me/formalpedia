-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.idealLattice_mul_homothetic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:03:14.096011+00:00
-- url     : https://prove2.me/submissions/7b820bc8-21db-457b-bf00-528165dbb0b8

import Mathlib
import Definitions.hex_b4.hex_8a.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupActionLattice
import Definitions.hex_22.hex_2c.Def_GroundTheory_GlobalFields_ComplexMultiplication_JInvariantHomothety
import Definitions.hex_38.hex_ba.Def_GroundTheory_GlobalFields_ComplexMultiplication_ClassGroupAction
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_56.hex_c3.Thm_GroundTheory_Global_Elliptic_idealLattice_mul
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
open NumberField Module WeierstrassCurve GroundTheory.Arith.Abelian
open scoped nonZeroDivisors
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {K : Type*} [Field K] [NumberField K] (σ : K →+* ℂ)
namespace GroundTheory.Global.Elliptic
theorem _root_.solution (I J : FractionalIdeal (𝓞 K)⁰ K) {c : ℂ} {Λ : Submodule ℤ ℂ}
    (h : (Λ : Set ℂ) = (c * ·) '' idealLattice σ I) :
    ((idealLattice σ J * Λ : Submodule ℤ ℂ) : Set ℂ) = (c * ·) '' idealLattice σ (J * I) := by
  have hΛ : Λ = (idealLattice σ I).map (LinearMap.mulLeft ℤ c) := by
    apply SetLike.coe_injective
    rw [h, Submodule.map_coe]
    rfl
  have key : idealLattice σ J * (idealLattice σ I).map (LinearMap.mulLeft ℤ c) =
      (idealLattice σ J * idealLattice σ I).map (LinearMap.mulLeft ℤ c) := by
    apply le_antisymm
    · rw [Submodule.mul_le]
      intro m hm x hx
      obtain ⟨n, hn, rfl⟩ := Submodule.mem_map.1 hx
      refine Submodule.mem_map.2 ⟨m * n, Submodule.mul_mem_mul hm hn, ?_⟩
      simp only [LinearMap.mulLeft_apply]
      ring
    · rw [Submodule.map_le_iff_le_comap, Submodule.mul_le]
      intro m hm n hn
      rw [Submodule.mem_comap, LinearMap.mulLeft_apply, show c * (m * n) = m * (c * n) by ring]
      exact Submodule.mul_mem_mul hm (Submodule.mem_map.2 ⟨n, hn, rfl⟩)
  rw [hΛ, key, idealLattice_mul, Submodule.map_coe]
  rfl
end GroundTheory.Global.Elliptic
