-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot33.PolarisationData.pol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:59:02.002137+00:00
-- url     : https://prove2.me/submissions/3d8976de-7e29-4f83-bbd6-1a428e9a1eb3

import Mathlib
import Definitions.hex_26.hex_b2.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PointsPropertyOfD7
import Definitions.hex_39.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaOneEightOfPolarisation
import Definitions.hex_48.hex_61.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaOneEightOfDifferent
import Theorems.hex_8e.hex_30.Thm_Formalism_MainNotions_UnusedSlot33_PolarisationData_conj_b
import Theorems.hex_02.hex_97.Thm_Formalism_MainNotions_UnusedSlot33_PolarisationData_b_ne_zero
import Theorems.hex_14.hex_7c.Thm_Formalism_MainNotions_UnusedSlot33_PolarisationData_mem_quot_smul
import Theorems.hex_e8.hex_c9.Thm_Formalism_MainNotions_UnusedSlot33_PolarisationData_spanSingleton_neg_one
import Theorems.hex_f5.hex_91.Thm_Formalism_MainNotions_UnusedSlot33_PolarisationData_diffEK
import Theorems.hex_80.hex_c7.Thm_Formalism_MainNotions_UnusedSlot33_PolarisationData_diffE
import Theorems.hex_89.hex_fe.Thm_Formalism_MainNotions_UnusedSlot33_PolarisationData_im_pos
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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


section
noncomputable section
namespace Formalism.MainNotions.UnusedSlot33
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.TwoAdicCyclotomicDecomposition Ideal
open scoped Pointwise
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices Formalism.FrobeniusOrbits.OrdUnimod
namespace PolarisationData
variable (D : D7)
local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E
private theorem smul_ne_bot' (σ : D.host.E ≃ₐ[ℚ] D.host.E) (I : Ideal (𝓞 D.host.E)) (hI : I ≠ ⊥) :
    σ • I ≠ ⊥ := by
  intro h
  apply hI
  have k : σ⁻¹ • σ • I = I := inv_smul_smul σ I
  rw [← k, h]
  first
    | simp
    | (rw [Ideal.pointwise_smul_def]; exact Ideal.map_bot)
end PolarisationData
end Formalism.MainNotions.UnusedSlot33
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.TwoAdicCyclotomicDecomposition Ideal
open scoped Pointwise
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices Formalism.FrobeniusOrbits.OrdUnimod
open Formalism.MainNotions.UnusedSlot33.PolarisationData
variable (D : D7)
local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E
namespace Formalism.MainNotions.UnusedSlot33.PolarisationData
theorem _root_.solution (hA : DiffK D) (hB : NormK D) : PolPart D := by
  intro cc hcc
  obtain ⟨β, hβ, hβspan⟩ := hA
  have hN0 : Ideal.absNorm cc ≠ 0 := fun h => hcc (Ideal.absNorm_eq_zero_iff.mp h)
  have hNE : ((Ideal.absNorm cc : ℕ) : D.host.E) ≠ 0 := by exact_mod_cast hN0
  have hb0 := b_ne_zero D
  have hNcc := hB cc hcc

  have hb𝔟 : D.host.𝔟 ≠ ⊥ := by
    intro h
    have k := D.host.𝔟_spec.2
    rw [h] at k
    simp at k
  have hAbot : Ideal.map (algebraMap (𝓞 D.host.K) (𝓞 D.host.E)) cc ≠ ⊥ := by
    intro h
    rw [h, bot_mul, eq_comm, Ideal.span_singleton_eq_bot] at hNcc
    exact hN0 (by exact_mod_cast hNcc)
  refine ⟨-1 / (((Ideal.absNorm cc : ℕ) : D.host.E) * D.host.sqrtMinusD), ?_, ?_,
    fun φ hφ => im_pos D (Ideal.absNorm cc) hN0 φ hφ, ?_⟩
  · have hs : D.host.sqrtMinusD ∈ D.host.K := IntermediateField.mem_adjoin_simple_self ℚ D.host.sqd
    exact div_mem (neg_mem (one_mem _)) (mul_mem (natCast_mem _ _) hs)
  · rw [map_div₀, map_neg, map_one, map_mul, map_natCast, conj_b, mul_neg, div_neg]
  · intro y

    have hprod : ((differentIdeal ℤ (𝓞 D.host.E) : Ideal (𝓞 D.host.E)) : FI) *
        (FractionalIdeal.spanSingleton _ (-1 / (((Ideal.absNorm cc : ℕ) : D.host.E) * D.host.sqrtMinusD)) *
          (((D.host.conj • Ideal.map (algebraMap (𝓞 D.host.K) (𝓞 D.host.E)) cc : Ideal (𝓞 D.host.E)) : FI) *
            ((D.host.conj • D.host.𝔟 : Ideal (𝓞 D.host.E)) : FI)⁻¹)) *
        (((Ideal.map (algebraMap (𝓞 D.host.K) (𝓞 D.host.E)) cc : Ideal (𝓞 D.host.E)) : FI) *
          (D.host.𝔟 : FI)⁻¹) = 1 := by
      have h1 : (D.host.𝔟 : FI) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr hb𝔟
      have h2 : ((D.host.conj • D.host.𝔟 : Ideal (𝓞 D.host.E)) : FI) ≠ 0 :=
        FractionalIdeal.coeIdeal_ne_zero.mpr (smul_ne_bot' D _ _ hb𝔟)
      have hN2 : ((Ideal.map (algebraMap (𝓞 D.host.K) (𝓞 D.host.E)) cc : Ideal (𝓞 D.host.E)) : FI) *
          ((D.host.conj • Ideal.map (algebraMap (𝓞 D.host.K) (𝓞 D.host.E)) cc : Ideal (𝓞 D.host.E)) : FI) =
          FractionalIdeal.spanSingleton _ ((Ideal.absNorm cc : ℕ) : D.host.E) := by
        rw [← FractionalIdeal.coeIdeal_mul, hNcc, FractionalIdeal.coeIdeal_span_singleton, map_natCast]
      have hsp : ((Ideal.span {β} : Ideal (𝓞 D.host.E)) : FI) =
          FractionalIdeal.spanSingleton _ D.host.sqrtMinusD := by
        rw [FractionalIdeal.coeIdeal_span_singleton]
        congr 1
      rw [diffE, diffEK, hβspan, FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_mul, hsp]
      calc _ = ((D.host.𝔟 : FI) * (D.host.𝔟 : FI)⁻¹) *
            (((D.host.conj • D.host.𝔟 : Ideal (𝓞 D.host.E)) : FI) *
              ((D.host.conj • D.host.𝔟 : Ideal (𝓞 D.host.E)) : FI)⁻¹) *
            ((((Ideal.map (algebraMap (𝓞 D.host.K) (𝓞 D.host.E)) cc : Ideal (𝓞 D.host.E)) : FI) *
              ((D.host.conj • Ideal.map (algebraMap (𝓞 D.host.K) (𝓞 D.host.E)) cc : Ideal (𝓞 D.host.E)) : FI)) *
            (FractionalIdeal.spanSingleton _ D.host.sqrtMinusD *
              FractionalIdeal.spanSingleton _
                (-1 / (((Ideal.absNorm cc : ℕ) : D.host.E) * D.host.sqrtMinusD)))) := by ring
        _ = 1 := by
          rw [mul_inv_cancel₀ h1, mul_inv_cancel₀ h2, hN2, FractionalIdeal.spanSingleton_mul_spanSingleton,
            FractionalIdeal.spanSingleton_mul_spanSingleton, one_mul, one_mul]
          have e : ((Ideal.absNorm cc : ℕ) : D.host.E) * (D.host.sqrtMinusD *
              (-1 / (((Ideal.absNorm cc : ℕ) : D.host.E) * D.host.sqrtMinusD))) = -1 := by
            field_simp
          rw [e, spanSingleton_neg_one]
    have hM0 : FractionalIdeal.spanSingleton _ (-1 / (((Ideal.absNorm cc : ℕ) : D.host.E) * D.host.sqrtMinusD)) *
          (((D.host.conj • Ideal.map (algebraMap (𝓞 D.host.K) (𝓞 D.host.E)) cc : Ideal (𝓞 D.host.E)) : FI) *
            ((D.host.conj • D.host.𝔟 : Ideal (𝓞 D.host.E)) : FI)⁻¹) ≠ 0 := by
      intro h
      rw [h, mul_zero, zero_mul] at hprod
      exact zero_ne_one hprod

    have hdual : FractionalIdeal.dual ℤ ℚ (FractionalIdeal.spanSingleton _
          (-1 / (((Ideal.absNorm cc : ℕ) : D.host.E) * D.host.sqrtMinusD)) *
          (((D.host.conj • Ideal.map (algebraMap (𝓞 D.host.K) (𝓞 D.host.E)) cc : Ideal (𝓞 D.host.E)) : FI) *
            ((D.host.conj • D.host.𝔟 : Ideal (𝓞 D.host.E)) : FI)⁻¹)) =
        ((Ideal.map (algebraMap (𝓞 D.host.K) (𝓞 D.host.E)) cc : Ideal (𝓞 D.host.E)) : FI) *
          (D.host.𝔟 : FI)⁻¹ := by
      rw [FractionalIdeal.dual_eq_mul_inv ℤ ℚ, ← inv_inv (FractionalIdeal.dual ℤ ℚ (1 : FI)),
        ← coeIdeal_differentIdeal ℤ ℚ D.host.E (𝓞 D.host.E), ← mul_inv]
      exact inv_eq_of_mul_eq_one_right hprod
    show y ∈ ((Ideal.map (algebraMap (𝓞 D.host.K) (𝓞 D.host.E)) cc : Ideal (𝓞 D.host.E)) : FI) *
          (D.host.𝔟 : FI)⁻¹ ↔ ∀ x ∈ ((Ideal.map (algebraMap (𝓞 D.host.K) (𝓞 D.host.E)) cc : Ideal (𝓞 D.host.E)) : FI) *
          (D.host.𝔟 : FI)⁻¹, _
    conv_lhs => rw [← hdual]
    rw [FractionalIdeal.mem_dual hM0]
    constructor
    · intro h x hx
      have hw := (mem_quot_smul D D.host.conj _ _ hb𝔟 x).2 hx
      have k := h _ (FractionalIdeal.mem_singleton_mul.2 ⟨_, hw, rfl⟩)
      rw [Algebra.traceForm_apply] at k
      rw [show -1 / (((Ideal.absNorm cc : ℕ) : D.host.E) * D.host.sqrtMinusD) * D.host.conj x * y =
        y * (-1 / (((Ideal.absNorm cc : ℕ) : D.host.E) * D.host.sqrtMinusD) * D.host.conj x) by ring]
      exact k
    · intro h u hu
      obtain ⟨w, hw, hweq⟩ := FractionalIdeal.mem_singleton_mul.1 hu
      have hw' : D.host.conj (D.host.conj.symm w) ∈
          ((D.host.conj • Ideal.map (algebraMap (𝓞 D.host.K) (𝓞 D.host.E)) cc : Ideal (𝓞 D.host.E)) : FI) *
            ((D.host.conj • D.host.𝔟 : Ideal (𝓞 D.host.E)) : FI)⁻¹ := by
        rw [AlgEquiv.apply_symm_apply]; exact hw
      have k := h _ ((mem_quot_smul D D.host.conj _ _ hb𝔟 _).1 hw')
      rw [AlgEquiv.apply_symm_apply] at k
      rw [Algebra.traceForm_apply]
      first
        | (rw [← hweq]; rw [show y * (-1 / (((Ideal.absNorm cc : ℕ) : D.host.E) * D.host.sqrtMinusD) * w) =
            -1 / (((Ideal.absNorm cc : ℕ) : D.host.E) * D.host.sqrtMinusD) * w * y by ring]; exact k)
        | (rw [hweq]; rw [show y * (-1 / (((Ideal.absNorm cc : ℕ) : D.host.E) * D.host.sqrtMinusD) * w) =
            -1 / (((Ideal.absNorm cc : ℕ) : D.host.E) * D.host.sqrtMinusD) * w * y by ring]; exact k)
end Formalism.MainNotions.UnusedSlot33.PolarisationData
