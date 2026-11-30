-- Prove2me | solution 1 for GlobalTheory.SUCong.RingUnr.exists_w
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:58:18.181573+00:00
-- url     : https://prove2.me/submissions/4c5bee08-b7f9-40ce-a5ed-0ab0c9b5cbc0

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_a3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemGenLatSmul
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_78.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapEqZeroIff
import Definitions.hex_cb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSubConjNotMem
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Definitions.hex_09.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalRingGoodAtUniformizer
import Theorems.hex_aa.hex_6a.Thm_GlobalTheory_SUCong_RingUnr_sig_tmul
import Theorems.hex_89.hex_0c.Thm_GlobalTheory_SUCong_RingUnr_sig_iota
import Theorems.hex_76.hex_f4.Thm_GlobalTheory_SUCong_RingUnr_tmul_algebraMap
import Theorems.hex_21.hex_3f.Thm_GlobalTheory_SUCong_RingUnr_tmul_mem
import Theorems.hex_b6.hex_a9.Thm_GlobalTheory_SUCong_RingUnr_iota_mem
import Theorems.hex_2f.hex_22.Thm_GlobalTheory_SUCong_RingUnr_coe_mem
import Theorems.hex_08.hex_70.Thm_GlobalTheory_SUCong_RingUnr_inv_mem
import Theorems.hex_d5.hex_e4.Thm_GlobalTheory_SUCong_RingUnr_exists_int_of_fixed
import Theorems.hex_31.hex_83.Thm_GlobalTheory_SUCong_RingUnr_algebraMap_ne_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a2.hex_52.Thm_GlobalTheory_SelfDualLatticeCompare_conj_conj
import Theorems.hex_96.hex_6e.Thm_GlobalTheory_UnramConjUnit_exists_sub_conj_notMem
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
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
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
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
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.SUCong
noncomputable section
open GlobalTheory GlobalTheory.SUCong GlobalTheory.SUCong.RingUnr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} (v : HeightOneSpectrum (𝓞 F))
local notation "A" => Fv F v ⊗[F] E
local notation "O" => v.adicCompletionIntegers F
namespace GlobalTheory.SUCong.RingUnr
theorem _root_.solution (h : IsCMExt F E σ) (hv : GlobalTheory.IndefiniteRowSideFullHecke.UnitaryLatticeOrthogonal.UnramAt F E v) :
    ∃ w ∈ intA (E := E) v, w + sigR (Fv F v) σ w = 1 ∧
      ∃ u ∈ intA (E := E) v, (w - sigR (Fv F v) σ w) * u = 1 := by
  obtain ⟨t, d, s, hd, hs, hsv⟩ := GlobalTheory.UnramConjUnit.exists_sub_conj_notMem h v hv
  have hti : IsIntegral ℤ (σ (t : E)) := t.2.map (σ : E →+* E).toIntAlgHom
  set t' : 𝓞 E := ⟨_, hti⟩ with ht'
  have hσσ := GlobalTheory.SelfDualLatticeCompare.conj_conj h
  obtain ⟨r, hr⟩ := exists_int_of_fixed h (t + t') (by
    show σ ((t : E) + σ t) = (t : E) + σ t
    rw [map_add, hσσ, add_comm])
  obtain ⟨n, hn⟩ := exists_int_of_fixed h (t * t') (by
    show σ ((t : E) * σ t) = (t : E) * σ t
    rw [map_mul, hσσ, mul_comm])
  have hr' : algebraMap F E (r : F) = (t : E) + σ t := by rw [hr]; rfl
  have hn' : algebraMap F E (n : F) = (t : E) * σ t := by rw [hn]; rfl
  have hsr' : (s : F) = (r : F) ^ 2 - 4 * (n : F) := by
    apply (algebraMap F E).injective
    rw [map_sub, map_pow, map_mul, map_ofNat, hs, hr', hn', hd]
    ring
  have hsr : s = r ^ 2 - 4 * n := RingOfIntegers.ext (by rw [hsr']; push_cast; rfl)
  set ι := algebraMap (Fv F v) A with hι
  set rF := algebraMap F (Fv F v) (r : F) with hrF
  set sF := algebraMap F (Fv F v) (s : F) with hsF
  have hs0 : sF ≠ 0 := algebraMap_ne_zero v hsv
  obtain ⟨c, hc, b, hb, b', hb', hbb, hcb⟩ :
      ∃ c ∈ O, ∃ b ∈ O, ∃ b' ∈ O, b * b' = 1 ∧ 2 * c + b * rF = 1 := by
    by_cases hrv : r ∈ v.asIdeal
    · have h2 : (2 : 𝓞 F) ∉ v.asIdeal := by
        intro h2
        apply hsv
        rw [hsr]
        refine sub_mem (Ideal.pow_mem_of_mem _ hrv 2 two_pos) ?_
        have : (4 : 𝓞 F) * n = 2 * (2 * n) := by ring
        rw [this]
        exact Ideal.mul_mem_right _ _ h2
      have h20 := algebraMap_ne_zero v h2
      refine ⟨(algebraMap F (Fv F v) ((2 : 𝓞 F) : F))⁻¹ * (1 - rF),
        mul_mem (inv_mem v h2) (sub_mem (one_mem _) (coe_mem v r)), 1, one_mem _, 1, one_mem _, one_mul 1, ?_⟩
      have e2 : algebraMap F (Fv F v) ((2 : 𝓞 F) : F) = 2 := by
        rw [show ((2 : 𝓞 F) : F) = 2 from rfl, map_ofNat]
      rw [e2] at h20 ⊢
      field_simp
      ring
    · have hr0 : rF ≠ 0 := algebraMap_ne_zero v hrv
      exact ⟨0, zero_mem _, rF⁻¹, inv_mem v hrv, rF, coe_mem v r, inv_mul_cancel₀ hr0, by
        rw [mul_zero, zero_add, inv_mul_cancel₀ hr0]⟩
  have e1 : (1 : Fv F v) ⊗ₜ[F] (t : E) + (1 : Fv F v) ⊗ₜ[F] σ t = ι rF := by
    rw [← TensorProduct.tmul_add, ← hr', tmul_algebraMap, one_mul]
  have e2 : (1 : Fv F v) ⊗ₜ[F] (t : E) - (1 : Fv F v) ⊗ₜ[F] σ t = (1 : Fv F v) ⊗ₜ[F] (d : E) := by
    rw [← TensorProduct.tmul_sub, hd]
  have e3 : (1 : Fv F v) ⊗ₜ[F] (d : E) * (1 : Fv F v) ⊗ₜ[F] (d : E) = ι sF := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← hs, tmul_algebraMap, one_mul]
  have hB : ι b * ι b' = 1 := by rw [← map_mul, hbb, map_one]
  have hS : ι sF⁻¹ * ι sF = 1 := by rw [← map_mul, inv_mul_cancel₀ hs0, map_one]
  have hC : ι 2 * ι c + ι b * ι rF = 1 := by rw [← map_mul, ← map_mul, ← map_add, hcb, map_one]
  have h2ι : ι 2 = 2 := map_ofNat ι 2
  refine ⟨ι c + ι b * (1 : Fv F v) ⊗ₜ[F] (t : E),
    add_mem (iota_mem v hc) (mul_mem (iota_mem v hb) (tmul_mem v (one_mem _) t)), ?_,
    ι (b' * sF⁻¹) * (1 : Fv F v) ⊗ₜ[F] (d : E),
    mul_mem (iota_mem v (mul_mem hb' (inv_mem v hsv))) (tmul_mem v (one_mem _) d), ?_⟩
  · rw [map_add, map_mul, sig_iota, sig_iota, sig_tmul]
    simp only [← hι]
    rw [h2ι] at hC
    linear_combination ι b * e1 + hC
  · rw [map_add, map_mul, sig_iota, sig_iota, sig_tmul, map_mul]
    simp only [← hι]
    linear_combination (ι b * ι b' * ι sF⁻¹ * (1 : Fv F v) ⊗ₜ[F] (d : E)) * e2 +
      (ι b * ι b' * ι sF⁻¹) * e3 + (ι sF⁻¹ * ι sF) * hB + hS
end GlobalTheory.SUCong.RingUnr
