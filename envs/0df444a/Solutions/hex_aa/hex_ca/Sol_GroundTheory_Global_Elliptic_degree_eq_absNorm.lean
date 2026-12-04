-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.degree_eq_absNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:02:51.422582+00:00
-- url     : https://prove2.me/submissions/e83c664c-736a-470f-87e8-4ea8d229e0b7

import Mathlib
import Definitions.hex_60.hex_4b.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityGalois
import Definitions.hex_5e.hex_62.Def_GroundTheory_GlobalFields_ComplexMultiplication_DualDescent
import Definitions.hex_34.hex_0f.Def_GroundTheory_GlobalFields_ComplexMultiplication_FrobeniusAtPrimesIsogeny
import Theorems.hex_1a.hex_19.Thm_GroundTheory_Global_Elliptic_invConst_comp
import Theorems.hex_92.hex_12.Thm_GroundTheory_Global_Elliptic_invConst_mem_homConstSet
import Theorems.hex_89.hex_bd.Thm_GroundTheory_Global_Elliptic_invConst_dualOver_mul
import Theorems.hex_54.hex_bb.Thm_GroundTheory_Global_Elliptic_invConst_ne_zero
import Theorems.hex_db.hex_66.Thm_GroundTheory_Global_Elliptic_homConstSet_symm
import Theorems.hex_0f.hex_04.Thm_GroundTheory_Global_Elliptic_primeUnit_val
import Theorems.hex_74.hex_51.Thm_GroundTheory_Global_Elliptic_primeUnit_inv_val
import Theorems.hex_34.hex_9c.Thm_GroundTheory_Global_Elliptic_absNorm_dvd_of_natCast_mem
import Theorems.hex_14.hex_c0.Thm_GroundTheory_Global_Elliptic_inv_absNorm_notMem_inv
import Theorems.hex_76.hex_c4.Thm_GroundTheory_Arith_Abelian_Isogeny_degree_comp
import Theorems.hex_ba.hex_11.Thm_GroundTheory_Arith_Abelian_degree_mulIsogeny
import Theorems.hex_06.hex_04.Thm_GroundTheory_Arith_Abelian_isogOfHom_toHom
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_d6.hex_09.Thm_GroundTheory_Global_Elliptic_endConst_apply
import Theorems.hex_53.hex_57.Thm_GroundTheory_Global_Elliptic_endConst_injective
import Theorems.hex_aa.hex_6e.Thm_GroundTheory_Global_Elliptic_map_mem_idealLattice
import Theorems.hex_37.hex_f4.Thm_GroundTheory_Global_Elliptic_mem_idealLattice
import Theorems.hex_e9.hex_bd.Thm_GroundTheory_Global_Elliptic_torusEquivPoint_mk
import Theorems.hex_c5.hex_0b.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_one
import Theorems.hex_39.hex_45.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_two
import Theorems.hex_39.hex_aa.Thm_GroundTheory_Global_Elliptic_weierstrassCoeff_zero
import Theorems.hex_c4.hex_00.Thm_GroundTheory_Global_homConst_toHom
import Theorems.hex_03.hex_e1.Thm_GroundTheory_Global_invConst_mulIsogeny
import Theorems.hex_f5.hex_5d.Thm_GroundTheory_Global_mem_homConstSet
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_9b.hex_69.Thm_P2M_GroundTheory_Global_Elliptic_latticeOfTau____29e4a99442e2
import Theorems.hex_03.hex_77.Thm_P2M_GroundTheory_Global_Elliptic_latticeOfTau____cd64e51b6620
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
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
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.coe_openNormalSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.openNormalSubgroupEquiv_apply
attribute [local simp] P2M_GroundTheory_Global_Elliptic_latticeOfTau____29e4a99442e2
attribute [local simp] P2M_GroundTheory_Global_Elliptic_latticeOfTau____cd64e51b6620
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
attribute [local simp] P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField Module WeierstrassCurve GroundTheory.Arith.Abelian IsDedekindDomain
open scoped nonZeroDivisors
universe u
variable {K : Type*} [Field K] [NumberField K] (σ₀ : K →+* ℂ) (hK : finrank ℚ K = 2)
  [IsTotallyComplex K]
include hK
namespace GroundTheory.Global.Elliptic
theorem _root_.solution {E E' : CMCurve K} (v : HeightOneSpectrum (𝓞 K))
    (hv : (Ideal.absNorm v.asIdeal).Prime) (φ : Isogeny E.curve E'.curve)
    (hφ : (homConstSet E.curve E'.curve : Set ℂ) =
      (invConst φ * ·) '' idealLattice σ₀ (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K)⁻¹) :
    φ.degree = Ideal.absNorm v.asIdeal := by
  classical
  set p := Ideal.absNorm v.asIdeal with hpdef
  set c := invConst φ with hcdef
  have hc : c ≠ 0 := invConst_ne_zero φ
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hv.ne_zero
  have hφu : (homConstSet E.curve E'.curve : Set ℂ) =
      (c * ·) '' idealLattice σ₀ ↑(primeUnit v)⁻¹ := by
    rw [primeUnit_inv_val]; exact hφ
  have hsym := homConstSet_symm σ₀ hK hc hφu
  rw [primeUnit_val] at hsym

  have hpmem : (p : ℂ) ∈ idealLattice σ₀ (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) := by
    have hx : ((p : K)) ∈ (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) := by
      have := FractionalIdeal.mem_coeIdeal_of_mem (S := (𝓞 K)⁰) (P := K) (Ideal.absNorm_mem v.asIdeal)
      simpa using this
    simpa using map_mem_idealLattice σ₀ hx
  have hν : c⁻¹ * p ∈ homConstSet E'.curve E.curve := by
    have h' : c⁻¹ * (p : ℂ) ∈ (homConstSet E'.curve E.curve : Set ℂ) := by
      rw [hsym]; exact ⟨p, hpmem, rfl⟩
    exact h'
  obtain ⟨Q, hQ⟩ := mem_homConstSet.1 hν
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    rw [map_zero] at hQ
    exact mul_ne_zero (inv_ne_zero hc) hp0 hQ.symm
  set ν := isogOfHom Q hQ0 with hνdef
  have hνc : invConst ν = c⁻¹ * p := by rw [← homConst_toHom, isogOfHom_toHom, hQ]

  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hv.ne_zero
  have hcomp : ν.comp φ = mulIsogeny E.curve p hpz := by
    have h1 : endConst E.curve (ν.comp φ).toHom = endConst E.curve (mulIsogeny E.curve p hpz).toHom := by
      rw [endConst_apply, endConst_apply, homConst_toHom, homConst_toHom, invConst_comp, hνc,
        invConst_mulIsogeny]
      field_simp
      push_cast
      ring
    have h2 := congrArg Subtype.val (endConst_injective h1)
    exact Subtype.ext h2
  have hdeg1 : ν.degree * φ.degree = p ^ 2 := by
    rw [← Isogeny.degree_comp, hcomp, degree_mulIsogeny]
    simp

  have hdvd : p ∣ φ.degree := by
    have hd : invConst (dualOver φ) ∈ (homConstSet E'.curve E.curve : Set ℂ) :=
      invConst_mem_homConstSet _
    rw [hsym] at hd
    obtain ⟨z, hz, hz'⟩ := hd
    obtain ⟨x, hx, rfl⟩ := (mem_idealLattice σ₀).1 hz
    have e := invConst_dualOver_mul φ
    rw [← hcdef, ← hz'] at e
    simp only at e
    have hx' : σ₀ x = σ₀ (φ.degree : K) := by
      rw [map_natCast, ← e]
      field_simp
    have hxK : x = φ.degree := σ₀.injective hx'
    rw [hxK] at hx
    obtain ⟨y, hy, hy'⟩ := (FractionalIdeal.mem_coeIdeal _).1 hx
    have : y = (φ.degree : 𝓞 K) := IsFractionRing.injective (𝓞 K) K (by rw [hy', map_natCast])
    rw [this] at hy
    exact absNorm_dvd_of_natCast_mem v hv hy
  obtain ⟨k, hk, hkdeg⟩ := (Nat.dvd_prime_pow hv).1 (Dvd.intro_left _ hdeg1)
  interval_cases k
  · rw [hkdeg, pow_zero] at hdvd
    exact absurd (Nat.le_of_dvd one_pos hdvd) (by have := hv.two_le; omega)
  · rw [hkdeg, pow_one]
  · exfalso
    have hν1 : ν.degree = 1 := by
      rw [hkdeg] at hdeg1
      have hp2 : 0 < p ^ 2 := pow_pos hv.pos 2
      nlinarith
    have e := invConst_dualOver_mul ν
    rw [hν1, hνc, Nat.cast_one] at e
    have hd : invConst (dualOver ν) ∈ (homConstSet E.curve E'.curve : Set ℂ) :=
      invConst_mem_homConstSet _
    rw [hφ] at hd
    obtain ⟨z, hz, hz'⟩ := hd
    obtain ⟨x, hx, rfl⟩ := (mem_idealLattice σ₀).1 hz
    rw [← hz'] at e
    simp only at e
    have e2 : σ₀ x * p = 1 := by
      rw [← e]
      field_simp
    have hx' : σ₀ x = σ₀ ((p : K))⁻¹ := by
      rw [map_inv₀, map_natCast]
      exact eq_inv_of_mul_eq_one_left e2
    rw [σ₀.injective hx'] at hx
    exact inv_absNorm_notMem_inv v hK hv hx
end GroundTheory.Global.Elliptic
