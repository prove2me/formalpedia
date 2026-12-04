-- Prove2me | solution 1 for Formalism.L2.SG.Pf.PointMatrixPhases.simple_eqF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:42:46.178564+00:00
-- url     : https://prove2.me/submissions/410774b6-19c6-465d-a19f-aa737960cee0

import Mathlib
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
import Definitions.hex_4b.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PointMatrixPhases
import Theorems.hex_0d.hex_3f.Thm_Formalism_L2_SG_Pf_PointMatrixPhases_same_phiF
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a9.hex_ce.Thm_Formalism_L2_SG_Pf_ptEntry_eq_pv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_a7.hex_66.Thm_P2M_Formalism_L2_SG_Pf_p__inv_004645fa3346
import Theorems.hex_34.hex_ee.Thm_P2M_Formalism_L2_SG_Pf_p__nb_142ca1574347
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open scoped Classical
namespace Formalism.L2.SG.Pf.PointMatrixPhases
open Formalism.MainNotions.S Formalism.L2.SG.Pf
variable {K : Type} [Field K] {N : ℕ}
private theorem pv_ne_zero_of_blocks_ne_zero : ∀ (bs : List (K × ℕ)), (∀ b ∈ bs, b.1 ≠ 0 ∧ 1 ≤ b.2) →
    ∀ i, i < (bs.map Prod.snd).sum → pv bs i ≠ 0 := by
  intro bs
  induction bs with
  | nil => intro _ i h; simp at h
  | cons b bs ih =>
    intro hb i h
    obtain ⟨t, s⟩ := b
    simp only [List.map_cons, List.sum_cons] at h
    simp only [pv]
    split_ifs with hi
    · exact (hb (t, s) (by simp)).1
    · exact ih (fun b hb' => hb b (by simp [hb'])) (i - s) (by omega)
private lemma mul_ptMat_apply_eq (p : Point K N) (A : Matrix (Fin N) (Fin N) K) (i j k : Fin N)
    (hk : k.val = pσ p.1 j.val) : (A * ptMat p) i j = A i k * pv p.1 k.val := by
  have hs : (p.1.map Prod.snd).sum = N := p.2.2
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · have e : ptMat p k j = pv p.1 k.val := by
      show ptEntry p.1 k.val j.val = _
      rw [ptEntry_eq_pv p.1 _ _ (by rw [hs]; exact k.isLt), if_pos]
      rw [hk, pσ_inv p.1 _ (by rw [hs]; exact j.isLt)]
    rw [e]
  · intro c _ hc
    have e : ptMat p c j = 0 := by
      show ptEntry p.1 c.val j.val = _
      rw [ptEntry_eq_pv p.1 _ _ (by rw [hs]; exact c.isLt), if_neg]
      intro e
      apply hc
      apply Fin.ext
      rw [hk, e, pσ_inv p.1 _ (by rw [hs]; exact c.isLt)]
    rw [e, mul_zero]
  · intro h; exact absurd (Finset.mem_univ k) h
private lemma ptMat_mul_apply_eq (p : Point K N) (A : Matrix (Fin N) (Fin N) K) (i j k : Fin N)
    (hk : k.val = pσ p.1 i.val) : (ptMat p * A) i j = pv p.1 i.val * A k j := by
  have hs : (p.1.map Prod.snd).sum = N := p.2.2
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · have e : ptMat p i k = pv p.1 i.val := by
      show ptEntry p.1 i.val k.val = _
      rw [ptEntry_eq_pv p.1 _ _ (by rw [hs]; exact i.isLt), if_pos hk]
    rw [e]
  · intro c _ hc
    have e : ptMat p i c = 0 := by
      show ptEntry p.1 i.val c.val = _
      rw [ptEntry_eq_pv p.1 _ _ (by rw [hs]; exact i.isLt), if_neg]
      intro e
      exact hc (Fin.ext (e.trans hk.symm))
    rw [e, zero_mul]
  · intro h; exact absurd (Finset.mem_univ k) h
end Formalism.L2.SG.Pf.PointMatrixPhases
end
end

set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PointMatrixPhases
open Formalism.MainNotions.S Formalism.L2.SG.Pf
variable {K : Type} [Field K] {N : ℕ}
namespace Formalism.L2.SG.Pf.PointMatrixPhases
theorem _root_.solution (p : Point K N) {n m : Matrix (Fin N) (Fin N) K} (hn : IsLoUni n) (hm : IsUpUni m)
    (h : n * ptMat p = ptMat p * m) : sgLoF n = sgUpF m := by
  have hs : (p.1.map Prod.snd).sum = N := p.2.2
  have hbs := p.2.1
  have hlt : ∀ i, i < N → pσ p.1 i < N := fun i hi => by
    have := pσ_lt p.1 i (by rw [hs]; exact hi); rwa [hs] at this
  have hinv : ∀ i, i < N → pσ p.1 (pσ p.1 i) = i := fun i hi => pσ_inv p.1 i (by rw [hs]; exact hi)
  have hv : ∀ i, i < N → pv p.1 i ≠ 0 := fun i hi => pv_ne_zero_of_blocks_ne_zero p.1 hbs i (by rw [hs]; exact hi)
  have key : ∀ (i j k l : Fin N), k.val = pσ p.1 j.val → l.val = pσ p.1 i.val →
      n i k * pv p.1 k.val = pv p.1 i.val * m l j := by
    intro i j k l hk hl
    have := congrFun (congrFun h i) j
    rwa [mul_ptMat_apply_eq p n i j k hk, ptMat_mul_apply_eq p m i j l hl] at this
  have hlo : ∀ a : Fin N, (if h : a.val + 1 < N then n ⟨a.val + 1, h⟩ a else 0) =
      if hS : sameBF p.1 N a.val then
        m ⟨pσ p.1 (a.val + 1), hlt _ hS.1⟩ ⟨pσ p.1 (a.val + 1) + 1, by rw [hS.2.1]; exact hlt _ a.isLt⟩
      else 0 := by
    intro a
    by_cases ha : a.val + 1 < N
    · rw [dif_pos ha]
      have K1 := key ⟨a.val + 1, ha⟩ ⟨pσ p.1 a.val, hlt _ a.isLt⟩ a ⟨pσ p.1 (a.val + 1), hlt _ ha⟩
        (hinv _ a.isLt).symm rfl
      split_ifs with hS
      · obtain ⟨_, h2, h3⟩ := hS
        have e : (⟨pσ p.1 a.val, hlt _ a.isLt⟩ : Fin N) =
            ⟨pσ p.1 (a.val + 1) + 1, by rw [h2]; exact hlt _ a.isLt⟩ := Fin.ext h2.symm
        have h3' : pv p.1 (Fin.val (⟨a.val + 1, ha⟩ : Fin N)) = pv p.1 a.val := h3
        rw [e, h3'] at K1
        exact mul_right_cancel₀ (hv _ a.isLt) (K1.trans (mul_comm _ _))
      · rcases pσ_nb p.1 hbs a.val (by rw [hs]; exact ha) with hsame | hgt
        · exact absurd ⟨ha, hsame.1, hsame.2⟩ hS
        · have e : m ⟨pσ p.1 (a.val + 1), hlt _ ha⟩ ⟨pσ p.1 a.val, hlt _ a.isLt⟩ = 0 :=
            (hm _ _).1 (by rw [Fin.lt_iff_val_lt_val]; exact hgt)
          rw [e, mul_zero] at K1
          exact (mul_eq_zero.1 K1).resolve_right (hv _ a.isLt)
    · rw [dif_neg ha, dif_neg (fun hS => ha hS.1)]
  have hup : ∀ b : Fin N, (if h : b.val + 1 < N then m b ⟨b.val + 1, h⟩ else 0) =
      if hS : sameBF p.1 N b.val then m b ⟨b.val + 1, hS.1⟩ else 0 := by
    intro b
    by_cases hb : b.val + 1 < N
    · rw [dif_pos hb]
      split_ifs with hS
      · rfl
      · rcases pσ_nb p.1 hbs b.val (by rw [hs]; exact hb) with hsame | hgt
        · exact absurd ⟨hb, hsame.1, hsame.2⟩ hS
        · have K1 := key ⟨pσ p.1 b.val, hlt _ b.isLt⟩ ⟨b.val + 1, hb⟩ ⟨pσ p.1 (b.val + 1), hlt _ hb⟩ b
            rfl (hinv _ b.isLt).symm
          have e : n ⟨pσ p.1 b.val, hlt _ b.isLt⟩ ⟨pσ p.1 (b.val + 1), hlt _ hb⟩ = 0 :=
            (hn _ _).1 (by rw [Fin.lt_iff_val_lt_val]; exact hgt)
          rw [e, zero_mul] at K1
          exact (mul_eq_zero.1 K1.symm).resolve_left (hv _ (hlt _ b.isLt))
    · rw [dif_neg hb, dif_neg (fun hS => hb hS.1)]
  unfold sgLoF sgUpF
  rw [Finset.sum_congr rfl (fun a _ => hlo a), Finset.sum_congr rfl (fun b _ => hup b)]
  set fe : Fin N → Fin N := fun a =>
    if hS : sameBF p.1 N a.val then ⟨pσ p.1 (a.val + 1), hlt _ hS.1⟩ else a with hfe
  have hinvol : Function.Involutive fe := by
    intro a
    by_cases hS : sameBF p.1 N a.val
    · have h2 := same_phiF p hS
      apply Fin.ext
      simp [hfe, hS, h2.1, h2.2]
    · simp [hfe, hS]
  refine Fintype.sum_equiv (hinvol.toPerm _) _ _ (fun a => ?_)
  by_cases hS : sameBF p.1 N a.val
  · have h2 := same_phiF p hS
    simp [hfe, hS, h2.1]
  · simp [hfe, hS]
end Formalism.L2.SG.Pf.PointMatrixPhases
