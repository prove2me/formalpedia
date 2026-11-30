-- Prove2me | solution 1 for Formalism.L2.Host.CharEx.deltaExists_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:54:39.802994+00:00
-- url     : https://prove2.me/submissions/0b15d662-196b-4721-8438-29b8d08b8bc8

import Definitions.hex_85.hex_89.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExGen
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_a8.hex_f3.Def_Formalism_LocalToGlobal_UnitaryNorms_CharExHost
import Theorems.hex_96.hex_66.Thm_Formalism_L2_Host_CharEx_aF_mem
import Theorems.hex_30.hex_85.Thm_Formalism_L2_Host_CharEx_aFi_mem
import Theorems.hex_ba.hex_2e.Thm_Formalism_L2_Host_CharEx_resFin_eq
import Theorems.hex_6a.hex_9d.Thm_Formalism_L2_Host_CharEx_resInf_eq
import Theorems.hex_d1.hex_c5.Thm_Formalism_L2_Host_CharEx_localIdele_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_fb.hex_3a.Thm_Formalism_L2_Host_CharEx_classExp
import Theorems.hex_13.hex_c9.Thm_Formalism_L2_Host_CharEx_exists_hchar_eq_on
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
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
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.L2.Host.CharEx
variable {R : Formalism.BasicNotions.Ranks} {H : Formalism.BasicNotions.Host R}
namespace Formalism.L2.Host.CharEx
theorem _root_.solution (hD : DivExtC) (hO : OpenUnits H.E) {p : ℕ} {Φ : Ideles H.E →* ℂˣ} (hq : DeltaQ (H := H) p Φ) :
    DeltaExists (H := H) p := by
  obtain ⟨χ, hχ⟩ := exists_hchar_eq_on hD hO (unitF (L := H.E) H.F)
    (le_sup_left : unitIdeles H.E ≤ unitIdeles H.E ⊔ idF (L := H.E) H.F) Φ hq.cont hq.glob
  have hU : ∀ u ∈ unitIdeles H.E, χ.1 u = Φ u := fun u hu => hχ u (Subgroup.mem_sup_left hu)
  refine ⟨χ, ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩⟩
  · obtain ⟨n, hn, hu⟩ := hq.finU
    obtain ⟨h, hh, hx⟩ := classExp H.E
    refine ⟨h * n, Nat.mul_pos hh hn, ?_⟩
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    obtain ⟨k, hk⟩ := hx x
    have hc : Continuous χ.1 ∧ ∀ k : H.Eˣ, χ.1 (diagUnits H.E k) = 1 := χ.2
    have e1 : χ.1 (x ^ h * diagUnits H.E k) = Φ (x ^ h * diagUnits H.E k) := hU _ hk
    rw [map_mul, hc.2 k, mul_one, map_pow] at e1
    have e2 : (χ.1 x) ^ (h * n) = 1 := by rw [pow_mul, e1, hu _ hk]
    simpa using e2
  · intro v k
    rw [resFin_eq H.F χ v k, hχ _ (aF_mem H.F v k)]
    exact hq.trivFin v k
  · intro w k
    rw [resInf_eq H.F χ w k, hχ _ (aFi_mem H.F w k)]
    exact hq.trivInf w k
  · intro v x hx hle
    show χ.1 (localIdele H.E v x) = 1
    rw [hU _ (localIdele_mem hx)]
    exact hq.tame v x hx hle
  · intro v hv x hx
    show χ.1 (localIdele H.E v x) = 1
    rw [hU _ (localIdele_mem hx)]
    exact hq.unr v hv x hx
  · intro v hv n
    have hloc : ∀ x, IsUnitAt v x → χ.loc v x = Φ (localIdele H.E v x) :=
      fun x hx => hU _ (localIdele_mem hx)
    constructor
    · intro h
      apply (hq.ine v hv n).1
      intro x hx
      rw [← hloc x hx]
      exact h x hx
    · intro h x hx
      rw [hloc x hx]
      exact (hq.ine v hv n).2 h x hx
end Formalism.L2.Host.CharEx
