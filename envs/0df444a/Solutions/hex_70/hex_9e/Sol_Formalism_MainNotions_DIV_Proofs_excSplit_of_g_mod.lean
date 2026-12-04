-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.excSplit_of_g_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:18:41.007592+00:00
-- url     : https://prove2.me/submissions/174b6aab-a555-44b2-99c7-afe9e65e03b8

import Definitions.hex_fc.hex_37.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSl
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_8c.hex_5c.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ExcSplitOfGMod
import Theorems.hex_e5.hex_d3.Thm_Formalism_MainNotions_DIV_Proofs_mod_eq_one_of_dvd
import Theorems.hex_7f.hex_bf.Thm_Formalism_MainNotions_DIV_Proofs_jacobi_neg_eq_one
import Theorems.hex_be.hex_35.Thm_Formalism_BasicNotions_D7_T_mod_cond
import Theorems.hex_5a.hex_cd.Thm_Formalism_BasicNotions_D7_d_prime
import Theorems.hex_ba.hex_52.Thm_Formalism_BasicNotions_D7_q_prime
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs
open Formalism.BasicNotions
namespace Formalism.MainNotions.DIV.Proofs
theorem _root_.solution {D : D7} (L : SizeData₂ D) (hg : ∀ i, D.host.g i % LevelStarExponents.condE D = 1) :
    Formalism.MainNotions.J.ExcSplit L := by
  intro u p hp hE
  by_cases hpd : p = D.host.d
  · exact Or.inl hpd
  right
  have hq := D.q_prime
  have hd := D.d_prime
  have hq8 : D.host.q % 8 = 3 := D.host.hyp.2.2.1
  have hd16 : D.host.d % 16 = 7 := D.host.hyp.2.2.2.1
  have hd2 : D.host.d ≠ 2 := by omega
  have hjac : ∀ N : ℕ, N % (D.host.QS * D.host.q * D.host.d) = 1 →
      jacobiSym (-(D.host.d : ℤ)) N = 1 := by
    intro N hN
    exact jacobi_neg_eq_one hd hd2
      (mod_eq_one_of_dvd hN ((((show 4 ∣ 2 ^ (D.R.e + 2) from ⟨2 ^ D.R.e, by ring⟩).trans D.host.tower_dvd).mul_right _).mul_right _) (by norm_num))
      (mod_eq_one_of_dvd hN (Dvd.intro_left _ rfl) hd.one_lt)
  have key : p ∈ D.host.small ∨ p = D.host.q ∨ jacobiSym (-(D.host.d : ℤ)) p = 1 := by
    unfold Formalism.MainNotions.LocalQuadraticParts.Exc at hE
    rcases (Nat.Prime.dvd_mul hp).1 hE with h | hT
    · rcases (Nat.Prime.dvd_mul hp).1 h with h | hG
      · rcases (Nat.Prime.dvd_mul hp).1 h with h | hd'
        · rcases (Nat.Prime.dvd_mul hp).1 h with h2 | hq'
          · exact Or.inl (Nat.mem_primeFactors.2 ⟨hp, h2, D.host.QS_pos.ne'⟩)
          · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp hq).1 hq'))
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hp hd).1 hd') hpd
      · obtain ⟨g, hgm, hpg⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hG
        have hgi : ∃ i, g = D.host.g i := by
          simp only [SizeData₂.gTypes, Finset.mem_insert, Finset.mem_singleton] at hgm
          rcases hgm with h | h
          · exact ⟨0, h⟩
          · exact ⟨1, h⟩
        obtain ⟨i, rfl⟩ := hgi
        have hpe := (Nat.prime_dvd_prime_iff_eq hp (D.host.g_prime i)).1 hpg
        subst hpe
        exact Or.inr (Or.inr (hjac _ (by have h := hg i; unfold LevelStarExponents.condE at h; exact h)))
    · have hpe := (Nat.prime_dvd_prime_iff_eq hp (D.mem u).A.T_prime).1 hT
      subst hpe
      exact Or.inr (Or.inr (hjac _ (D.T_mod_cond u)))
  have hcls : D.host.cls p = PrimeClass.ram2 ∨ D.host.cls p = PrimeClass.ramQ ∨
      D.host.cls p = PrimeClass.splitK := by
    unfold Host.cls primeClass
    by_cases h1 : p ∈ D.host.small
    · rw [if_pos h1]; exact Or.inl rfl
    by_cases h2 : p = D.host.q
    · rw [if_neg h1, if_pos h2]; exact Or.inr (Or.inl rfl)
    rw [if_neg h1, if_neg h2, if_neg hpd, if_pos ((key.resolve_left h1).resolve_left h2)]
    exact Or.inr (Or.inr rfl)
  intro hin
  unfold Formalism.MainNotions.InertK at hin
  rcases hcls with h | h | h <;> rw [h] at hin <;> rcases hin with hin | hin <;> cases hin
end Formalism.MainNotions.DIV.Proofs
