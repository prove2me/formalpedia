-- Prove2me | solution 1 for GlobalTheory.LvT.LocF.incf_up_existsUnique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:18:47.323941+00:00
-- url     : https://prove2.me/submissions/3dd8af04-1e51-4840-b68c-d6b2019c1011

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_6b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimeIncidenceFiniteFibresStable
import Theorems.hex_cc.hex_20.Thm_GlobalTheory_LvT_LocF_incf_smul
import Theorems.hex_21.hex_58.Thm_GlobalTheory_LvT_LocF_incf_mem_of_ne
import Theorems.hex_18.hex_ed.Thm_GlobalTheory_LvT_LocF_incf_f_q
import Theorems.hex_ad.hex_3b.Thm_GlobalTheory_LvT_LocF_incf_q_mem
import Theorems.hex_2c.hex_cc.Thm_GlobalTheory_LvT_LocF_incf_ker_ext
import Theorems.hex_44.hex_88.Thm_GlobalTheory_LvT_LocF_incf_frame
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT
open Formalism.BasicNotions Classical NumberField
open GlobalTheory.LvT.LocF
variable {q : ℕ} {F : Type} [Field F] {Lc : LocF q F} {n : ℕ}
namespace GlobalTheory.LvT.LocF
theorem _root_.solution (p : PP Lc n) (x : Fin n → Lc.K) (hx : p.1.f x = 1) : ∃! r, p.IsUp x r := by
  have hxL : x ∈ p.1.L := incf_mem_of_ne p (by simp [hx])
  have hq := Lc.q_ne
  refine existsUnique_of_exists_of_unique ?_ fun a b ha hb =>
    incf_ker_ext a b (ha.2.1.trans hb.2.1.symm) ha.2.2 hb.2.2
  set L := p.1.L ⊔ Submodule.span Lc.O {((q : Lc.K))⁻¹ • x} with hL
  have hmem : ∀ y, y ∈ L ↔ ∃ l ∈ p.1.L, ∃ a : Lc.O, y = l + a • ((q : Lc.K))⁻¹ • x := fun y => by
    rw [hL, Submodule.mem_sup]
    constructor
    · rintro ⟨l, hl, z, hz, rfl⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
      exact ⟨l, hl, a, rfl⟩
    · rintro ⟨l, hl, a, rfl⟩
      exact ⟨l, hl, _, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), rfl⟩
  have hqe : ∀ (l : Fin n → Lc.K) (a : Lc.O),
      (q : Lc.K) • (l + a • ((q : Lc.K))⁻¹ • x) = (q : Lc.K) • l + a • x := fun l a => by
    rw [smul_add, smul_comm (q : Lc.K) a, smul_smul (q : Lc.K), mul_inv_cancel₀ hq, one_smul]
  have hqL : ∀ y ∈ L, (q : Lc.K) • y ∈ p.1.L := fun y hy => by
    obtain ⟨l, hl, a, rfl⟩ := (hmem y).1 hy
    rw [hqe]
    exact add_mem (incf_q_mem _ hl) (p.1.L.smul_mem _ hxL)
  have he : ((q : Lc.K))⁻¹ • x ∈ L := (hmem _).2 ⟨0, zero_mem _, 1, by simp⟩
  have hfe : p.1.f ((q : Lc.K) • ((q : Lc.K))⁻¹ • x) = 1 := by
    rw [smul_smul, mul_inv_cancel₀ hq, one_smul, hx]
  refine ⟨⟨⟨L, fun y => if y ∈ L then p.1.f ((q : Lc.K) • y) else 0⟩, incf_frame p hx, ?_, ?_, ?_, ?_⟩,
    hxL, ?_, ?_⟩
  · intro y hy z hz
    simp only at hy hz ⊢
    rw [if_pos hy, if_pos hz, if_pos (add_mem hy hz), smul_add, p.2.add _ (hqL y hy) _ (hqL z hz)]
  · intro a y hy
    simp only at hy ⊢
    rw [if_pos hy, if_pos (L.smul_mem a hy), smul_comm, p.2.smul _ _ (hqL y hy)]
  · intro y hy
    simp only at hy ⊢
    rw [if_neg hy]
  · exact ⟨_, by simp only; rw [if_pos he, hfe]; exact one_ne_zero⟩
  · ext y
    simp only [PP.ker, Set.mem_setOf_eq, SetLike.mem_coe]
    constructor
    · rintro ⟨hy, hf⟩
      rw [if_pos hy] at hf
      obtain ⟨l, hl, a, rfl⟩ := (hmem y).1 hy
      rw [hqe, p.2.add _ (incf_q_mem _ hl) _ (p.1.L.smul_mem _ hxL), incf_f_q p hl, p.2.smul _ _ hxL, hx,
        zero_add, mul_one] at hf
      obtain ⟨b, hb⟩ := (Lc.res_ker a).1 hf
      have : a • ((q : Lc.K))⁻¹ • x = b • x := by
        rw [incf_smul, incf_smul, smul_smul, hb]
        congr 1
        field_simp
      rw [this]
      exact add_mem hl (p.1.L.smul_mem _ hxL)
    · intro hy
      have hy' : y ∈ L := (hmem _).2 ⟨y, hy, 0, by simp⟩
      exact ⟨hy', by rw [if_pos hy', incf_f_q p hy]⟩
  · simp only
    rw [if_pos he, hfe]
end GlobalTheory.LvT.LocF
