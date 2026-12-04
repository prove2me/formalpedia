-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_evS_e0L_4a584d1de720
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:31:29.487172+00:00
-- url     : https://prove2.me/submissions/9d567ba0-d520-4306-a2f4-711ed2270433

import Definitions.hex_06.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeH
import Definitions.hex_9a.hex_91.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeL
import Theorems.hex_7f.hex_2d.Thm_P2M_Formalism_BasicNotions_Examples__NZ_exists_etaZ_9529eb7e10cf
import Theorems.hex_e3.hex_4a.Thm_P2M_Formalism_BasicNotions_Examples__NZ_PsiU_apply_fb9969d55032
import Theorems.hex_de.hex_82.Thm_P2M_Formalism_BasicNotions_Examples__NZ_evS_e0F_fb59a23d5bba
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_04.hex_eb.Thm_P2M_Formalism_BasicNotions_Examples__NZ_evS_esZ_ne_427e4833f6b3
import Theorems.hex_51.hex_97.Thm_P2M_Formalism_BasicNotions_Examples__NZ_evS_esZ_one_cfadaa65a069
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8



set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.BasicNotions NumberField IsDedekindDomain Polynomial
attribute [local instance] neZero_g fact_g Classical.propDecidable
variable {R : Ranks} (H : Host R)
variable (K : Type) [Field K] [CharZero K]
variable (Lb : Lbl H) (what₂ : Rows.Data R) (h : NHyp H what₂)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (ht : THyp H) :
    evS (fun g => ((PsiU H K Lb what₂ h g : Kˣ) : K)) (e0L H Lb what₂ h K) = 1 := by
  have e : (fun g => ((PsiU H K Lb what₂ h g : Kˣ) : K)) =
      fun g : G0g (ndG H Lb what₂ h) => ∏ kv : Ix (ndG H Lb what₂ h), ((psiU H K kv.1 kv.2 (g kv) : Kˣ) : K) :=
    funext fun g => PsiU_apply H K Lb what₂ h g
  rw [e]
  refine evS_e0F H K (ndG H Lb what₂ h) (esL Lb K) (fun kv x => ((psiU H K kv.1 kv.2 x : Kˣ) : K)) (tupL Lb)
    (goodT_tupL H Lb what₂ h) ?_
  rintro ⟨k, v⟩ p
  have hv' : (v : Fin R.f).1 ≠ 0 ∨ (v : Fin R.f).1 = 0 := (em _).symm
  show evS (fun x => ((psiU H K k v x : Kˣ) : K)) (esZ K _ (Lb.fA k) (Lb.fB k) p) = if p = tupL Lb k v then 1 else 0
  rcases hv' with hv | hv
  · obtain ⟨x, hx⟩ := exists_etaZ H ht k
    have hψ : (fun y => ((psiU H K k v y : Kˣ) : K)) =
        ⇑((Units.coeHom K).comp ((Units.map (Int.castRingHom K).toMonoidHom).comp (etaZ H k))) := by
      funext y; unfold psiU; rw [if_pos hv]; rfl
    rw [hψ, evS_esZ_ne (Lb.ne k) _ x (by
      show (((etaZ H k x : ℤˣ) : ℤ) : K) ≠ 1
      rw [hx]; norm_num)]
    have ht' : tupL Lb k v = Lb.fA k := by unfold tupL; rw [if_pos (by simpa using hv)]
    rw [ht']
    split_ifs <;> rfl
  · have hψ : (fun y => ((psiU H K k v y : Kˣ) : K)) = fun _ => 1 := by
      funext y; unfold psiU; rw [if_neg (not_not.mpr hv)]; rfl
    rw [hψ, evS_esZ_one (Lb.ne k)]
    have ht' : tupL Lb k v = Lb.fB k := by unfold tupL; rw [if_neg (by simpa using hv)]
    rw [ht']
    split_ifs <;> rfl
end Formalism.BasicNotions.Examples₂.NZ
