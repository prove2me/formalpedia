-- Prove2me | solution 1 for GlobalTheory.LvT.LevModel.inc_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:14:24.334387+00:00
-- url     : https://prove2.me/submissions/57a427ff-4608-423b-b57e-78b6ce8b2253

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_c5.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_InfiniteGroup
import Theorems.hex_56.hex_aa.Thm_GlobalTheory_LvT_LevModel_dq_inv_mv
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


section
noncomputable section
namespace GlobalTheory.LvT.LevModel
open Formalism.BasicNotions Classical
section Pairs
variable {q : ℕ} {F : Type} [Field F] {Lc : LocF q F} {n : ℕ}
private lemma stdPair_f_apply (a : Fin n) {x : Fin n → Lc.K} (h : x ∈ Lc.std n) :
    (stdPair Lc a).1.f x = Lc.res ⟨x a, (mem_std x).1 h a⟩ := by
  unfold stdPair
  exact dif_pos h
end Pairs
variable {D : D7} {u : D.what₂.Word}
end GlobalTheory.LvT.LevModel
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.LevModel
open Formalism.BasicNotions Classical
variable {q : ℕ} {F : Type} [Field F] {Lc : LocF q F} {n : ℕ}
namespace GlobalTheory.LvT.LevModel
theorem _root_.solution (a : Fin n) : (stdPair Lc a).Inc (actPP (dq Lc a) (stdPair Lc a)) := by
  have hq : (q : Lc.K) ≠ 0 := Lc.q_ne
  have hqO : (q : Lc.K) ∈ Lc.O := natCast_mem Lc.O q
  have he : (Pi.single a 1 : Fin n → Lc.K) ∈ Lc.std n := (mem_std _).2 fun b => by
    by_cases hb : b = a
    · subst hb
      rw [Pi.single_eq_same]
      exact Lc.O.one_mem
    · rw [Pi.single_eq_of_ne hb]
      exact Lc.O.zero_mem
  have hfe : (stdPair Lc a).1.f (Pi.single a 1) = 1 := by
    rw [stdPair_f_apply a he]
    have h1 : (⟨(Pi.single a (1 : Lc.K) : Fin n → Lc.K) a, (mem_std _).1 he a⟩ : Lc.O) = 1 :=
      Subtype.ext (by simp)
    rw [h1, map_one]
  refine ⟨Pi.single a 1, hfe, he, ?_, ?_⟩
  · ext y
    have hz : ∀ b, mvO (dq Lc a)⁻¹ y b = if b = a then (q : Lc.K) * y b else y b :=
      fun b => dq_inv_mv a y b
    change mvO (dq Lc a)⁻¹ y ∈ Lc.std n ∧ (stdPair Lc a).1.f (mvO (dq Lc a)⁻¹ y) = 0 ↔ y ∈ Lc.std n
    constructor
    · rintro ⟨hL, hf⟩
      rw [stdPair_f_apply a hL] at hf
      obtain ⟨w, hw⟩ := (Lc.res_ker _).1 hf
      refine (mem_std y).2 fun b => ?_
      by_cases hb : b = a
      · rw [hb]
        have h0 : mvO (dq Lc a)⁻¹ y a = (q : Lc.K) * w := hw
        rw [hz, if_pos rfl] at h0
        rw [mul_left_cancel₀ hq h0]
        exact w.2
      · have h2 := (mem_std _).1 hL b
        rwa [hz, if_neg hb] at h2
    · intro hy
      have hy' := (mem_std y).1 hy
      have hL : mvO (dq Lc a)⁻¹ y ∈ Lc.std n := (mem_std _).2 fun b => by
        rw [hz]
        split_ifs
        · exact Lc.O.mul_mem hqO (hy' b)
        · exact hy' b
      refine ⟨hL, ?_⟩
      rw [stdPair_f_apply a hL]
      exact (Lc.res_ker _).2 ⟨⟨y a, hy' a⟩, by
        show mvO (dq Lc a)⁻¹ y a = (q : Lc.K) * y a
        rw [hz, if_pos rfl]⟩
  · have hz2 : mvO (dq Lc a)⁻¹ (((q : Lc.K))⁻¹ • (Pi.single a 1 : Fin n → Lc.K)) = Pi.single a 1 := by
      funext b
      rw [dq_inv_mv]
      by_cases hb : b = a
      · subst hb
        simp [hq]
      · simp [hb]
    show (stdPair Lc a).1.f (mvO (dq Lc a)⁻¹ (((q : Lc.K))⁻¹ • (Pi.single a 1 : Fin n → Lc.K))) = 1
    rw [hz2]
    exact hfe
end GlobalTheory.LvT.LevModel
