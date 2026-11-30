-- Prove2me | solution 1 for GlobalTheory.LvT.LocF.incf_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:06:31.176239+00:00
-- url     : https://prove2.me/submissions/23bc6a99-e104-4584-a8b5-2160de86e2c0

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_6b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimeIncidenceFiniteFibresStable
import Theorems.hex_3f.hex_0a.Thm_GlobalTheory_LvT_LocF_incf_inv_mem
import Theorems.hex_84.hex_f8.Thm_GlobalTheory_LvT_LocF_incf_mem_std
import Theorems.hex_cc.hex_20.Thm_GlobalTheory_LvT_LocF_incf_smul
import Theorems.hex_21.hex_58.Thm_GlobalTheory_LvT_LocF_incf_mem_of_ne
import Theorems.hex_18.hex_ed.Thm_GlobalTheory_LvT_LocF_incf_f_q
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_LvT_LocF_incf_surj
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
theorem _root_.solution (p : PP Lc n) {x : Fin n → Lc.K} (hx : p.1.f x = 1) :
    ∃ h, Lc.IsFrame n h (p.1.L ⊔ Submodule.span Lc.O {((q : Lc.K))⁻¹ • x}) := by
  obtain ⟨h, hh⟩ := p.2.lat
  have hxL : x ∈ p.1.L := incf_mem_of_ne p (by simp [hx])
  obtain ⟨u, rfl⟩ := incf_surj h x
  have hu := (incf_mem_std _).1 ((hh u).1 hxL)
  have hq := Lc.q_ne
  have hqO : (q : Lc.K) ∈ Lc.O := natCast_mem _ _
  obtain ⟨j, hj⟩ : ∃ j, Lc.res ⟨u j, hu j⟩ ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    choose y hy using fun k => (Lc.res_ker _).1 (hcon k)
    have : u = (q : Lc.K) • fun k => (y k : Lc.K) := funext fun k => by simpa using hy k
    rw [this, Matrix.mulVec_smul, incf_f_q p ((hh _).2 ((incf_mem_std _).2 fun k => (y k).2))] at hx
    exact zero_ne_one hx
  obtain ⟨hj0, hji⟩ := incf_inv_mem _ hj
  simp only at hj0 hji
  set A : Matrix (Fin n) (Fin n) Lc.K := (1 : Matrix (Fin n) (Fin n) Lc.K).updateCol j (((q : Lc.K))⁻¹ • u) with hA
  have hdet : A.det ≠ 0 := by
    rw [hA, ← Matrix.cramer_apply, Matrix.cramer_one]
    simp [hq, hj0]
  have hAy : ∀ (y : Fin n → Lc.K), A.mulVec y = Function.update y j 0 + y j • (((q : Lc.K))⁻¹ • u) := by
    intro y
    funext k
    simp only [hA, Matrix.mulVec, dotProduct, Matrix.updateCol_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), if_pos rfl, add_comm,
      Finset.sum_congr rfl (g := fun i => if k = i then y i else 0)
        (fun i hi => by rw [if_neg (Finset.ne_of_mem_erase hi), Matrix.one_apply]; split_ifs <;> simp),
      Finset.sum_ite_eq]
    by_cases hk : k = j
    · subst hk; simp; ring
    · simp [hk, Function.update_of_ne hk]; ring
  refine ⟨h * Matrix.GeneralLinearGroup.mkOfDetNeZero A hdet, fun y => ?_⟩
  have hv : ((h * Matrix.GeneralLinearGroup.mkOfDetNeZero A hdet : GL (Fin n) Lc.K) : Matrix (Fin n) (Fin n) Lc.K)
      = (h : Matrix (Fin n) (Fin n) Lc.K) * A := rfl
  rw [hv, ← Matrix.mulVec_mulVec, hAy, Submodule.mem_sup, incf_mem_std]
  constructor
  · rintro ⟨l, hl, z, hz, hlz⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have h1 : Function.update y j 0 + y j • (((q : Lc.K))⁻¹ • u) - (a : Lc.K) • (((q : Lc.K))⁻¹ • u) ∈ Lc.std n := by
      rw [← hh, Matrix.mulVec_sub, ← hlz, Matrix.mulVec_smul, Matrix.mulVec_smul, incf_smul]
      simpa using hl
    rw [incf_mem_std] at h1
    have h2 := h1 j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.update_self] at h2
    intro k
    by_cases hk : k = j
    · subst hk
      convert add_mem (mul_mem (mul_mem h2 hqO) hji) a.2 using 1
      field_simp
      ring
    · have h3 := h1 k
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.update_of_ne hk] at h3
      convert sub_mem h3 (mul_mem (mul_mem h2 hji) (hu k)) using 1
      field_simp
      ring
  · intro hy
    refine ⟨Matrix.mulVec (h : Matrix (Fin n) (Fin n) Lc.K) (Function.update y j 0), ?_,
      (⟨y j, hy j⟩ : Lc.O) • _, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
    · refine (hh _).2 ((incf_mem_std _).2 fun k => ?_)
      by_cases hk : k = j
      · subst hk; simp
      · rw [Function.update_of_ne hk]; exact hy k
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, incf_smul]
end GlobalTheory.LvT.LocF
