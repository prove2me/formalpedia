-- Prove2me | solution 1 for GlobalTheory.EisensteinCongruence.coeff_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:06:13.531479+00:00
-- url     : https://prove2.me/submissions/ed42da78-3200-4c4c-9639-b79f95aaa8ec

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_6d.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsWeierstrassPMulOde
import Definitions.hex_d0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuotientEqLinearPowCharOfDerivativeEqZero
import Definitions.hex_88.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeierstrassPTorsionIntegralAndDistinctMod
import Definitions.hex_61.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ThreeDistinctRoots
import Definitions.hex_ab.hex_21.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeierstrassPComplexMultiplicationCongruenceModPr
import Theorems.hex_15.hex_b4.Thm_GlobalTheory_EisensteinCongruence_exists_three_roots
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory GlobalTheory.EisensteinCongruence
namespace GlobalTheory.EisensteinCongruence
theorem _root_.solution {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (g₂ g₃ a b : k)
    (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) (hd : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0) (ha : a ≠ 0)
    (hdvd : (4 * X ^ 3 - C g₂ * X - C g₃ : k[X]) ∣
      4 * (C a * X ^ p + C b) ^ 3 - C g₂ * (C a * X ^ p + C b) - C g₃) :
    b = 0 ∧ g₂ = a ^ 2 * g₂ ^ p ∧ g₃ = a ^ 3 * g₃ ^ p := by
  let K := AlgebraicClosure k
  let ι : k →+* K := algebraMap k K
  have hι : Function.Injective ι := ι.injective
  haveI : CharP K p := charP_of_injective_ringHom hι p
  have h2' : (2 : K) ≠ 0 := by
    have := (map_ne_zero_iff ι hι).mpr h2
    rwa [map_ofNat] at this
  have h3' : (3 : K) ≠ 0 := by
    have := (map_ne_zero_iff ι hι).mpr h3
    rwa [map_ofNat] at this
  have ha' : ι a ≠ 0 := (map_ne_zero_iff ι hι).mpr ha
  have hd' : ι g₂ ^ 3 - 27 * ι g₃ ^ 2 ≠ 0 := by
    have := (map_ne_zero_iff ι hι).mpr hd
    simpa [map_ofNat] using this
  obtain ⟨x, y, z, hxy, hxz, hyz, hx, hy, hz⟩ := exists_three_roots (ι g₂) (ι g₃) h2' hd'
  have key : ∀ e : K, 4 * e ^ 3 - ι g₂ * e - ι g₃ = 0 →
      12 * ι a ^ 2 * ι b * (e ^ p) ^ 2 + (12 * ι a * ι b ^ 2 - ι g₂ * ι a + ι a ^ 3 * ι g₂ ^ p) * e ^ p
        + (4 * ι b ^ 3 - ι g₂ * ι b - ι g₃ + ι a ^ 3 * ι g₃ ^ p) = 0 := by
    intro e he
    obtain ⟨q, hq⟩ := hdvd
    have e1 := congrArg (Polynomial.eval₂RingHom ι e) hq
    simp only [map_mul, map_sub, map_add, map_pow, map_ofNat, coe_eval₂RingHom, eval₂_C,
      eval₂_X] at e1
    rw [he, zero_mul] at e1
    have e2 := congrArg (frobenius K p) he
    simp only [map_mul, map_sub, map_pow, map_ofNat, map_zero] at e2
    simp only [frobenius_def] at e2
    linear_combination e1 - ι a ^ 3 * e2
  have inj : ∀ u v : K, u ≠ v → u ^ p - v ^ p ≠ 0 := fun u v h h' =>
    h (frobenius_inj K p (sub_eq_zero.mp h'))
  have kx := key x hx
  have ky := key y hy
  have kz := key z hz
  have i1 := inj x y hxy
  have i2 := inj x z hxz
  have i3 := inj y z hyz
  generalize x ^ p = u at *
  generalize y ^ p = v at *
  generalize z ^ p = w at *
  set c₂ := 12 * ι a ^ 2 * ι b with hc₂
  set c₁ := 12 * ι a * ι b ^ 2 - ι g₂ * ι a + ι a ^ 3 * ι g₂ ^ p with hc₁
  set c₀ := 4 * ι b ^ 3 - ι g₂ * ι b - ι g₃ + ι a ^ 3 * ι g₃ ^ p with hc₀
  have j1 : c₂ * (u + v) + c₁ = 0 := by
    apply mul_left_cancel₀ i1; linear_combination kx - ky
  have j2 : c₂ * (u + w) + c₁ = 0 := by
    apply mul_left_cancel₀ i2; linear_combination kx - kz
  have j3 : c₂ = 0 := by
    apply mul_left_cancel₀ i3; linear_combination j1 - j2
  have j4 : c₁ = 0 := by linear_combination j1 - (u + v) * j3
  have j5 : c₀ = 0 := by linear_combination kx - u ^ 2 * j3 - u * j4
  have h12 : (12 : K) ≠ 0 := by
    have : (12 : K) = 2 * 2 * 3 := by norm_num
    rw [this]; exact mul_ne_zero (mul_ne_zero h2' h2') h3'
  have hb : ι b = 0 := by
    have := mul_eq_zero.mp (hc₂ ▸ j3)
    rcases this with h | h
    · exact absurd h (mul_ne_zero h12 (pow_ne_zero _ ha'))
    · exact h
  rw [hc₁, hb] at j4
  rw [hc₀, hb] at j5
  refine ⟨hι (by rw [hb, map_zero]), hι ?_, hι ?_⟩
  · rw [map_mul, map_pow, map_pow]
    apply mul_left_cancel₀ ha'
    linear_combination -j4
  · rw [map_mul, map_pow, map_pow]
    linear_combination -j5
end GlobalTheory.EisensteinCongruence
