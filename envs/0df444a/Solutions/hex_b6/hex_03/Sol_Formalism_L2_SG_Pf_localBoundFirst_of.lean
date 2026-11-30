-- Prove2me | solution 1 for Formalism.L2.SG.Pf.localBoundFirst_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:56:07.876426+00:00
-- url     : https://prove2.me/submissions/10296966-17cb-4c75-84f9-c6f22380646d

import Mathlib
import Definitions.hex_53.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGDict
import Definitions.hex_64.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGDictPf
import Theorems.hex_f9.hex_f4.Thm_Formalism_L2_SG_Pf_massS_congr
import Theorems.hex_21.hex_b8.Thm_Formalism_L2_SG_Pf_amp_congr
import Theorems.hex_ce.hex_ff.Thm_Formalism_L2_SG_Pf_amp_false
import Theorems.hex_6c.hex_f6.Thm_Formalism_L2_SG_Pf_massS_false
import Theorems.hex_de.hex_50.Thm_Formalism_L2_SG_Pf_massE_eq
import Theorems.hex_f5.hex_bd.Thm_Formalism_L2_SG_Pf_massSubset_le_geometric
import Theorems.hex_cc.hex_40.Thm_Formalism_L2_SG_Pf_sum_wt_mul_massS_le_inv_pow_mul_total_mass
import Theorems.hex_08.hex_a0.Thm_Formalism_L2_SG_Pf_be_ge_two
import Theorems.hex_7f.hex_6b.Thm_Formalism_L2_SG_Pf_one_le_Jmax
import Theorems.hex_7c.hex_5b.Thm_Formalism_L2_SG_Pf_Jmax_le_r
import Theorems.hex_f4.hex_f3.Thm_Formalism_L2_SG_Pf_one_le_beJ
import Theorems.hex_5f.hex_15.Thm_Formalism_L2_SG_Pf_Icard_le_be
import Theorems.hex_1f.hex_52.Thm_Formalism_L2_SG_Pf_typOf_be
import Theorems.hex_d6.hex_b8.Thm_Formalism_L2_SG_Pf_typOf_kind
import Theorems.hex_8d.hex_4e.Thm_Formalism_L2_SG_Pf_typOf_eq_FF
import Theorems.hex_11.hex_f6.Thm_Formalism_L2_SG_Pf_two_mul_A0_le
import Theorems.hex_95.hex_75.Thm_Formalism_L2_SG_Pf_A1_le_Hp_pow
import Theorems.hex_da.hex_a1.Thm_Formalism_L2_SG_Pf_nnR_nonneg
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_9f.hex_7a.Thm_Formalism_MainNotions_KappaEndpoints_ng_Hp_ge_one
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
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
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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



set_option autoImplicit false
noncomputable section
open scoped Classical
open ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.MainNotions.BridgeLemma Formalism.MainNotions.KappaEndpoints Formalism.L2.SG.NGDict
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} {P : FPair H r}
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hOK : M.OK) {k : ℕ} (hk : 4 * r + 7 ≤ k) (hG : P.Gv ≠ 0)
    (hex : ∃ (d : Datum P) (t : Term V M r), IsTermOver P d t)
    (hHp : StepHp P) {R : Reps P} {d0 : Datum P} (hS : Steps k R d0) :
    Nonempty (NGCore1 k R d0 22 7) := by
  obtain ⟨hFin, hBB, hC2, hC1, hAl, hE, hTy⟩ := hS
  obtain ⟨d1, t1, ht1⟩ := hex
  have hH : 1 ≤ P.Hp := ng_Hp_ge_one hOK hG ht1
  have hq2 := two_le_residue_card hOK
  have hq : (2 : ℝ) ≤ qF F := by exact_mod_cast hq2
  have hH2 : (2 : ℝ) ≤ P.Hp := le_trans hq hHp
  have hk2 : 2 ≤ k := by omega
  have hfin := hTy.1
  set Sset := {x : TyV | ∃ (d : Datum P) (t : Term V M r), IsTermOver P d t ∧ BBne (H := H) t ∧
    typOf H t = x} with hSset
  let typ : Term V M r → Option {x // x ∈ hfin.toFinset} := fun t =>
    if h : typOf H t ∈ hfin.toFinset then some ⟨_, h⟩ else none
  have hmemRT : ∀ (d : Datum P) (t : Term V M r), t ∈ R.RT d → BBne (H := H) t →
      typOf H t ∈ hfin.toFinset :=
    fun d t ht hB => hfin.mem_toFinset.2 ⟨d, t, (R.hRT d).1 ht, hB, rfl⟩
  have htypS : ∀ (d : Datum P) (t : Term V M r), t ∈ R.RT d → BBne (H := H) t →
      ∀ x : {x // x ∈ hfin.toFinset}, (typ t = some x ↔ typOf H t = x.1) := by
    intro d t ht hB x
    simp only [typ, dif_pos (hmemRT d t ht hB), Option.some.injEq]
    constructor
    · intro h; rw [← h]
    · intro h; exact Subtype.ext h
  have htypN : ∀ (d : Datum P) (t : Term V M r), t ∈ R.RT d → BBne (H := H) t → typ t ≠ none := by
    intro d t ht hB
    simp only [typ, dif_pos (hmemRT d t ht hB)]
    exact Option.some_ne_none _
  have hwit : ∀ x : {x // x ∈ hfin.toFinset}, ∃ (d : Datum P) (t : Term V M r), IsTermOver P d t ∧
      BBne (H := H) t ∧ typOf H t = x.1 := fun x => hfin.mem_toFinset.1 x.2
  have hpow : ∀ x : {x // x ∈ hfin.toFinset},
      x.1.be = qF F ^ Nat.log (qF F) x.1.be ∧ 1 ≤ Nat.log (qF F) x.1.be := by
    intro x
    obtain ⟨d, t, ht, hB, hx⟩ := hwit x
    obtain ⟨hF, _, ⟨i, hi⟩, _⟩ := hBB d t ht
    have h2 := be_ge_two hB hF
    rw [← hx, typOf_be, hi, Nat.log_pow (by omega)]
    refine ⟨rfl, ?_⟩
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · rw [hi, h0] at h2; simp at h2
    · exact h0
  have hbe1 : ∀ x : {x // x ∈ hfin.toFinset}, (1 : ℝ) ≤ (x.1.be : ℝ) := by
    intro x
    have h := (hpow x).1
    have : 1 ≤ x.1.be := by rw [h]; exact Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this
  refine ⟨{
    Ds := hFin.1.choose
    off := hFin.1.choose_spec
    summ := hFin.2
    Ty := Option {x // x ∈ hfin.toFinset}
    fin := inferInstance
    typ := typ
    be := fun τ => τ.elim 1 (fun x => (x.1.be : ℝ))
    I := fun τ => τ.elim 1 (fun x => if x.1.kindBe then (x.1.be : ℝ) else (x.1.be : ℝ) / qF F)
    card := ?_
    be1 := ?_
    I0 := ?_
    Ibe := ?_
    c2 := ?_
    c1 := ?_
    isBe := fun τ => τ.elim True (fun x => x.1.kindBe = true)
    Ial := ?_
    e := ?_ }⟩
  · rw [Fintype.card_option, Fintype.card_coe]
    have hn : (hfin.toFinset.card : ℝ) ≤ P.Hp ^ (r + 2) := by
      rw [← Set.ncard_eq_toFinset_card Sset hfin]; exact hTy.2
    have hp0 := pow_nonneg (show (0 : ℝ) ≤ P.Hp by linarith) (r + 2)
    have hp1 : (1 : ℝ) ≤ P.Hp ^ (r + 2) := one_le_pow₀ hH
    push_cast
    calc (hfin.toFinset.card : ℝ) + 1 ≤ P.Hp ^ (r + 2) + P.Hp ^ (r + 2) := by linarith
      _ ≤ P.Hp * P.Hp ^ (r + 2) := by nlinarith
      _ = P.Hp ^ (r + 3) := by ring
      _ ≤ _ := pow_le_pow_right₀ hH (by nlinarith)
  · rintro (_ | x)
    · exact le_rfl
    · exact hbe1 x
  · rintro (_ | x)
    · simp
    · simp only [Option.elim]
      split_ifs <;> positivity
  · rintro (_ | x)
    · exact le_rfl
    · simp only [Option.elim]
      split_ifs
      · exact le_rfl
      · exact div_le_self (Nat.cast_nonneg _) (by linarith)
  · intro τ d
    rcases τ with _ | x
    · have h1 := massSubset_le_geometric hOK hk2 hBB hC2 hH d.1.1 (hFin.2 d.1) (fun t => BBne (H := H) t ∧ typ t = none) 0
        (fun t ht hSt => absurd hSt.2 (htypN _ t ht hSt.1))
      simp only [pow_zero, one_pow, mul_one] at h1
      simp only [Option.elim, one_pow, mul_one]
      exact le_trans h1 (two_mul_A0_le hH2)
    · rcases hkind : x.1.kindBe with _ | _
      · have hN := hpow x
        have h1 := massSubset_le_geometric hOK hk2 hBB hC2 hH d.1.1 (hFin.2 d.1) (fun t => BBne (H := H) t ∧ typ t = some x)
          (Nat.log (qF F) x.1.be - 1) (fun t ht hSt => by
            have hT := (R.hRT d.1.1).1 ht
            have hty := (htypS _ t ht hSt.1 x).1 hSt.2
            have hnT : ¬ IsTypeBe H t := by
              rw [← typOf_kind, hty, hkind]; simp
            have h2 := hAl d.1.1 t hT hSt.1 hnT
            rw [← typOf_be, hty, hN.1] at h2
            have e : ((qF F ^ Nat.log (qF F) x.1.be : ℕ) : ℝ) / (qF F : ℝ) =
                ((qF F ^ (Nat.log (qF F) x.1.be - 1) : ℕ) : ℝ) := by
              have : Nat.log (qF F) x.1.be = (Nat.log (qF F) x.1.be - 1) + 1 := by omega
              rw [this, pow_succ]
              push_cast
              try simp only [Nat.add_sub_cancel]
              field_simp
            rw [e] at h2
            exact_mod_cast h2)
        simp only [Option.elim, hkind, ↓reduceIte, Bool.false_eq_true]
        have e : (x.1.be : ℝ) / (qF F : ℝ) = (qF F : ℝ) ^ (Nat.log (qF F) x.1.be - 1) := by
          obtain ⟨L, hL⟩ : ∃ L, Nat.log (qF F) x.1.be = L + 1 := ⟨_, (Nat.sub_add_cancel hN.2).symm⟩
          have hb : (x.1.be : ℝ) = (qF F : ℝ) ^ (Nat.log (qF F) x.1.be) := by exact_mod_cast hN.1
          rw [hb, hL, Nat.add_sub_cancel, pow_succ, mul_div_assoc,
            div_self (ne_of_gt (by linarith) : (qF F : ℝ) ≠ 0), mul_one]
        rw [e]
        exact le_trans h1 (mul_le_mul_of_nonneg_right (two_mul_A0_le hH2) (by positivity))
      · have hN := hpow x
        have h1 := massSubset_le_geometric hOK hk2 hBB hC2 hH d.1.1 (hFin.2 d.1) (fun t => BBne (H := H) t ∧ typ t = some x)
          (Nat.log (qF F) x.1.be) (fun t ht hSt => by
            have hT := (R.hRT d.1.1).1 ht
            have hty := (htypS _ t ht hSt.1 x).1 hSt.2
            obtain ⟨hF, _⟩ := hBB d.1.1 t hT
            calc Icard H t ≤ be H t := Icard_le_be hF
              _ = _ := by rw [← typOf_be, hty, ← hN.1])
        simp only [Option.elim, hkind, ↓reduceIte]
        have e : (x.1.be : ℝ) = (qF F : ℝ) ^ (Nat.log (qF F) x.1.be) := by
          rw [hN.1]; push_cast; simp only [Nat.log_pow (show 1 < qF F by omega)]
        rw [e]
        exact le_trans h1 (mul_le_mul_of_nonneg_right (two_mul_A0_le hH2) (by positivity))
  · intro τ
    rcases τ with _ | x
    · refine le_trans (sum_wt_mul_massS_le_inv_pow_mul_total_mass hC1 hH hFin.1.choose hFin.1.choose_spec hFin.2 1 le_rfl _
        (fun d t ht hSt => absurd hSt.2 (htypN d t ht hSt.1))) ?_
      simp only [Option.elim, Nat.cast_one, one_pow, inv_one, mul_one]
      exact mul_le_mul_of_nonneg_right (A1_le_Hp_pow hH2) (nnR_nonneg _ _)
    · have hb1 : 1 ≤ x.1.be := by exact_mod_cast hbe1 x
      refine le_trans (sum_wt_mul_massS_le_inv_pow_mul_total_mass hC1 hH hFin.1.choose hFin.1.choose_spec hFin.2 x.1.be hb1 _
        (fun d t ht hSt => by rw [← typOf_be, (htypS d t ht hSt.1 x).1 hSt.2])) ?_
      simp only [Option.elim]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (A1_le_Hp_pow hH2) (by positivity))
        (nnR_nonneg _ _)
  · intro τ hτ
    rcases τ with _ | x
    · exact absurd trivial hτ
    · simp only [Option.elim] at hτ ⊢
      rw [if_neg hτ]
  · intro τ d hτ
    rcases τ with _ | x
    · have h : ∀ t ∈ R.RT d.1.1, (BBne (H := H) t ∧ typ t = none ↔ False) :=
        fun t ht => ⟨fun h => htypN _ t ht h.1 h.2, False.elim⟩
      rw [amp_congr R d.1.1 h, massS_congr R d.1.1 h, amp_false, massS_false]
      simp
    · simp only [Option.elim] at hτ
      obtain ⟨d', t0, ht0, hB0, hx0⟩ := hwit x
      have hT0 : IsTypeBe H t0 := by rw [← typOf_kind, hx0]; exact hτ
      have hF0 := (hBB d' t0 ht0).1
      have hx : x.1 = ⟨true, be H t0, Jmax H t0, beJ H t0⟩ := by
        rw [← hx0]; unfold typOf; rw [if_pos hT0]
      have h : ∀ t ∈ R.RT d.1.1, (BBne (H := H) t ∧ typ t = some x ↔
          FF H (be H t0) (Jmax H t0) (beJ H t0) t) := by
        intro t ht
        constructor
        · rintro ⟨hB, hty⟩
          rw [← typOf_eq_FF, ← hx]
          exact (htypS _ t ht hB x).1 hty
        · intro hFF
          have hB : BBne (H := H) t := hFF.1.1
          refine ⟨hB, (htypS _ t ht hB x).2 ?_⟩
          rw [hx]
          exact (typOf_eq_FF t _ _ _).2 hFF
      rw [amp_congr R d.1.1 h, massS_congr R d.1.1 h]
      refine hE d.1.1 _ _ _ (be_ge_two hB0 hF0) (one_le_Jmax hB0) (Jmax_le_r hT0) (one_le_beJ hF0) ?_
      rw [massE_eq R d.1.1 (hFin.2 d.1)]
      exact ENNReal.ofReal_ne_top
end Formalism.L2.SG.Pf
