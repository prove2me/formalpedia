-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.PlaneGramSpan.col_est
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:22:48.747246+00:00
-- url     : https://prove2.me/submissions/c9d01b8e-8f2d-4b4a-b35b-f3833e9c628c

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_89.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardFilterValLt
import Definitions.hex_5f.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrSpanG
import Theorems.hex_1d.hex_b8.Thm_Formalism_MainNotions_G_Joints_PlaneGramSpan_colH_onePath
import Theorems.hex_ed.hex_c6.Thm_Formalism_MainNotions_G_Joints_PlaneGramSpan_Kcol_congr
import Theorems.hex_53.hex_f0.Thm_Formalism_MainNotions_G_Joints_PlaneGramSpan_Kcol_unused
import Theorems.hex_ba.hex_24.Thm_Formalism_MainNotions_G_Joints_PlaneGramSpan_Psi_one
import Theorems.hex_ac.hex_1f.Thm_Formalism_MainNotions_G_Joints_PlaneGramSpan_colH_const
import Theorems.hex_35.hex_b6.Thm_P2M_Formalism_MainNotions_G_Joints_PlaneGramSpan_valS_zero__238785b13c33
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_80.hex_e1.Thm_Formalism_G0_WalkSharpP_le_top
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_99.hex_90.Thm_Formalism_MainNotions_G_Joints_HomD_zero
import Theorems.hex_0a.hex_70.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_zero
import Theorems.hex_9a.hex_2d.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_lift_Kcol_map
import Theorems.hex_2a.hex_3d.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_valS_map
import Theorems.hex_19.hex_1f.Thm_Formalism_MainNotions_G_Joints_col_clause3
import Theorems.hex_f2.hex_e0.Thm_Formalism_MainNotions_G_Joints_valS_one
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
open MvPolynomial Finset
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.PlaneGramSpan
open Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.G.Joints.PlaneGramSpan
theorem _root_.solution (h3b : Formalism.MainNotions.PlaneGramData.PathSpanAtRing O) {N r : ℕ} [NeZero r] {LL : Letters (Fin N)} {d : Fin N → ℕ}
    (P : PPath r N LL d) (c : ℤ) (J : Finset (Fin r))
    (hJ : J.card = if 1 ≤ c then colH (pEnd P.mu) c else r - colH (pEnd P.mu) c) (i : Fin N) :
    ((((if 1 ≤ c ∧ colH (P.mu i.succ) c = r then 1 else 0) -
        (if c ≤ 0 ∧ colH (P.mu i.succ) c < r then 1 else 0) : ℤ)) : WithTop ℤ)
      ≤ valS LL {j | j ≤ i} (Kcol (KK O) P.mu c N J) := by
  have hr : 0 < r := NeZero.pos r
  by_cases hun : ∀ i : Fin N, ¬ IsUsed P.mu c i
  · have hc := colH_const P.mu c hun i.succ
    rw [P.zero, colH_zero] at hc
    have h0 : ((if 1 ≤ c ∧ colH (P.mu i.succ) c = r then 1 else 0) -
        (if c ≤ 0 ∧ colH (P.mu i.succ) c < r then 1 else 0) : ℤ) = 0 := by
      rw [hc]
      by_cases h1 : c ≤ 0
      · rw [if_pos h1, if_neg (by omega), if_neg (by omega)]; rfl
      · rw [if_neg h1, if_neg (by omega), if_neg (by omega)]; rfl
    rw [h0, Kcol_unused _ _ _ hun]
    unfold extOne
    split_ifs
    · rw [valS_one]; rfl
    · rw [valS_zero']; exact le_top
  · simp only [not_forall, not_not] at hun
    obtain ⟨i0, hi0⟩ := hun
    obtain ⟨e, he⟩ : ∃ e : ℤ, e = if 1 ≤ c then 0 else 1 := ⟨_, rfl⟩
    have he' : (e = 0 ∧ 1 ≤ c) ∨ (e = 1 ∧ c ≤ 0) := by
      by_cases h : 1 ≤ c
      · left; rw [he, if_pos h]; exact ⟨rfl, h⟩
      · right; rw [he, if_neg h]; exact ⟨rfl, by omega⟩
    obtain ⟨c0, hc0⟩ : ∃ c0 : ℤ, c0 = 1 - e := ⟨_, rfl⟩
    have hH : ∀ (i : Fin (N + 1)) (c' : ℤ), colH ((onePath P c).mu i) c' =
        if c' + e ≤ 0 then r else if c' + e = 1 then colH (P.mu i) c else 0 := by
      intro i c'; rw [he]; exact colH_onePath P c i c'
    have hH0 : ∀ i, colH ((onePath P c).mu i) c0 = colH (P.mu i) c := by
      intro i
      rw [hH, if_neg (by omega), if_pos (by omega)]
    have hused : IsUsed (onePath P c).mu c0 i0 := by
      unfold IsUsed; rw [hH0, hH0]; exact hi0
    have hmem := col_clause3 (onePath P c) c0 i0 hused
    have hun' : ∀ c', c' ≠ c0 → ∀ i : Fin N, ¬ IsUsed (onePath P c).mu c' i := by
      intro c' hc' i
      unfold IsUsed
      rw [hH, hH, if_neg (by omega : ¬ c' + e = 1), if_neg (by omega : ¬ c' + e = 1)]
      exact not_not.2 rfl
    have hc1 : 1 ≤ c ↔ 1 ≤ c0 := by omega
    set I' : ℤ → Finset (Fin r) := fun c' => if c' = c0 then J else ∅ with hI'
    have hSt : IsSt (onePath P c).mu I' := by
      refine ⟨fun c' hc' => ?_, fun c' => ?_, fun c' t => ?_⟩
      · show (if c' = c0 then J else ∅) = ∅
        rw [if_neg]; rintro rfl; exact hc' hmem
      · show (if c' = c0 then J else ∅).card = _
        have hE : pEnd (onePath P c).mu = (onePath P c).mu (Fin.last N) := rfl
        rw [hE, hH]
        by_cases h : c' = c0
        · rw [if_pos h, hJ, h, if_neg (by omega : ¬ c0 + e ≤ 0), if_pos (by omega : c0 + e = 1)]
          by_cases hc : 1 ≤ c
          · rw [if_pos hc, if_pos (hc1.1 hc)]; rfl
          · rw [if_neg hc, if_neg (fun x => hc (hc1.2 x))]; rfl
        · rw [if_neg h, Finset.card_empty]
          split_ifs <;> omega
      · refine Finset.card_le_card (Finset.filter_subset_filter _ ?_)
        by_cases h1 : 1 ≤ c'
        · have : tabCol I' (c' + 1) = ∅ := by
            unfold tabCol; rw [if_pos (by omega)]; exact if_neg (by omega)
          rw [this]; exact Finset.empty_subset _
        · by_cases h2 : c' = c0
          · have : tabCol I' (c' + 1) = ∅ := by
              unfold tabCol; rw [if_pos (by omega)]; exact if_neg (by omega)
            rw [this]; exact Finset.empty_subset _
          · have : tabCol I' c' = univ := by
              unfold tabCol; rw [if_neg h1]
              show univ \ (if c' = c0 then J else ∅) = univ
              rw [if_neg h2]; simp
            rw [this]; exact Finset.subset_univ _
    have key := (h3b N r LL _).2 (onePath P c) I' hSt i
    rw [Psi_one O (onePath P c).mu c0 hmem hun' I' (fun c' h => if_neg h)] at key
    have hJ' : I' c0 = J := if_pos rfl
    rw [hJ', ← Kcol_congr O P.mu (onePath P c).mu c c0 hc1 (fun i => (hH0 i).symm) N] at key
    rw [← StandardMonomialSpace.lift_Kcol_map (algebraMap O (KK O)) P.mu c N J,
      StandardMonomialSpace.valS_map _ (IsFractionRing.injective O (KK O))]
    refine le_trans (le_of_eq ?_) key
    congr 1
    show _ = (if (lastIdx r).val < colH (P.mu i.succ) c then (1 : ℤ) else 0) - (if 1 ≤ c then 0 else 1)
    have hl : (lastIdx r).val = r - 1 := rfl
    have hle := colH_le (P.mu i.succ) c
    rw [hl]
    split_ifs <;> omega
end Formalism.MainNotions.G.Joints.PlaneGramSpan
