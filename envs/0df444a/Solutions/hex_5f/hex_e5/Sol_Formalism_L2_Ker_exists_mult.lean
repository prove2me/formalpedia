-- Prove2me | solution 1 for Formalism.L2.Ker.exists_mult
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:50:24.748854+00:00
-- url     : https://prove2.me/submissions/618921b2-496b-40b5-b158-83381ef6560a

import Definitions.hex_b7.hex_19.Def_Formalism_LocalToGlobal_KernelLattices_XiIndCClass
import Definitions.hex_6a.hex_c9.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_MatrixFormFourfoldBlock
import Definitions.hex_3f.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LocalComponentGL
import Definitions.hex_74.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_LogarithmEquivalence
import Definitions.hex_c8.hex_dc.Def_Lemmata_GeneralBFactThirdTer_Imports
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Theorems.hex_87.hex_c4.Thm_Formalism_L2_Ker_primary_pow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
open Formalism.L2.Col Formalism.HermitianLatticesTheory NumberField IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.L2.Ker
theorem _root_.solution (c : ℕ) (hc : 0 < c) (e : HeightOneSpectrum (𝓞 E) → ℤ) (Q : HeightOneSpectrum (𝓞 E)) :
    ∃ t : 𝓞 E, t ∉ Q.asIdeal ∧ ∀ Q' : HeightOneSpectrum (𝓞 E), ∃ v ρ : 𝓞 E, v ∉ Q'.asIdeal ∧
      algebraMap (𝓞 E) E v * (((c : E) ^ e Q')⁻¹ * (algebraMap (𝓞 E) E t * (c : E) ^ e Q)) = algebraMap (𝓞 E) E ρ := by
  classical
  have hcE : (c : E) ≠ 0 := by exact_mod_cast hc.ne'
  have hc0 : (c : 𝓞 E) ≠ 0 := by exact_mod_cast hc.ne'
  choose K hK using fun Q' : HeightOneSpectrum (𝓞 E) => primary_pow Q' ((c : 𝓞 E) ^ (e Q' - e Q).toNat) (pow_ne_zero _ hc0)
  have hfin : {v : HeightOneSpectrum (𝓞 E) | v.asIdeal ∣ Ideal.span {(c : 𝓞 E)}}.Finite :=
    Ideal.finite_factors (by rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hc0)
  obtain ⟨t, ht⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := insert Q hfin.toFinset) (fun Q' => Q'.asIdeal)
    (fun Q' => if Q' = Q then 1 else K Q')
    (fun Q' _ => Q'.prime) (fun Q' _ Q'' _ h h' => h (HeightOneSpectrum.ext h')) (fun Q' => if Q'.1 = Q then 1 else 0)
  refine ⟨t, fun htQ => ?_, fun Q' => ?_⟩
  · have h1 := ht Q (Finset.mem_insert_self _ _)
    simp only [if_true, pow_one] at h1
    have h2 : (1 : 𝓞 E) ∈ Q.asIdeal := by
      have : (1 : 𝓞 E) = t - (t - 1) := by ring
      rw [this]; exact Ideal.sub_mem _ htQ h1
    exact Q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h2)
  · have hz : ((c : E) ^ e Q')⁻¹ * (algebraMap (𝓞 E) E t * (c : E) ^ e Q) = algebraMap (𝓞 E) E t * (c : E) ^ (e Q - e Q') := by
      rw [zpow_sub₀ hcE]; field_simp
    rw [hz]
    obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg (e Q - e Q')
    · refine ⟨1, t * (c : 𝓞 E) ^ m, fun h => Q'.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h), ?_⟩
      rw [hm, zpow_natCast]; simp
    · have hm' : (e Q' - e Q).toNat = m := by omega
      rw [hm, zpow_neg, zpow_natCast]
      by_cases hd : (c : 𝓞 E) ∈ Q'.asIdeal
      · by_cases hQQ : Q' = Q
        · subst hQQ
          have : m = 0 := by omega
          subst this
          refine ⟨1, t, fun h => Q'.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
        · have hQT : Q' ∈ insert Q hfin.toFinset := by
            apply Finset.mem_insert_of_mem
            rw [Set.Finite.mem_toFinset]
            show Q'.asIdeal ∣ _
            rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hd
          have h1 := ht Q' hQT
          simp only [hQQ, if_false, sub_zero] at h1
          obtain ⟨v, hv, ρ, hρ⟩ := hK Q' _ h1
          rw [hm'] at hρ
          refine ⟨v, ρ, hv, ?_⟩
          have h2 := congrArg (algebraMap (𝓞 E) E) hρ
          simp only [map_mul, map_pow, map_natCast] at h2
          field_simp
          linear_combination h2
      · refine ⟨(c : 𝓞 E) ^ m, t, fun h => hd (Q'.isPrime.mem_of_pow_mem _ h), ?_⟩
        simp only [map_pow, map_natCast]
        field_simp
end Formalism.L2.Ker
