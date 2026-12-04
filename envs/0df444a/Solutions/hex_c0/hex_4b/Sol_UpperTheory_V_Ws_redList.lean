-- Prove2me | solution 1 for UpperTheory.V.Ws.redList
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:01:15.467316+00:00
-- url     : https://prove2.me/submissions/2afa283d-3ffc-446a-8cdc-52937e4ceddf

import Definitions.hex_98.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_RedIdeal
import Definitions.hex_92.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_GeAlgTop
import Definitions.hex_a2.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_CompactIntegralFields_RedList
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_42.hex_69.Thm_UpperTheory_V_GradeZeroInterpolatingElement_geAlg
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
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
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom


section
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
private theorem UpperTheory.V.Ws.redM_key : ∀ a b c d e f g h : Bool,
    (∀ i j k, redM a b c d e f g h i j = true → redM a b c d e f g h j k = true → redM a b c d e f g h i k = true) →
    (∀ i j, redM a b c d e f g h i j = true) ∨
      ∃ S ∈ redTypes, ∀ i j, i ≠ j → wt i j ∉ S → redM a b c d e f g h i j = false := by
  decide +kernel
private theorem UpperTheory.V.Ws.redT_ex : ∀ S ∈ redTypes, ∃ i j, i ≠ j ∧ wt i j ∉ S := by
  decide +kernel
private theorem UpperTheory.V.Ws.red_rel (G : Fin 4 → Fin 4 → Prop) (h0 : ∀ i, G i i)
    (h1 : ∀ i j k, G i j → G j k → G i k) (h2 : ∀ i j, G i j → G j.rev i.rev) :
    (∀ i j, G i j) ∨ ∃ S ∈ redTypes, ∀ i j, i ≠ j → wt i j ∉ S → ¬ G i j := by
  classical
  have h3 : ∀ i j, G i j ↔ G j.rev i.rev := fun i j => ⟨h2 i j, fun h => by simpa using h2 _ _ h⟩
  have hM : ∀ i j, redM (decide (G 0 1)) (decide (G 0 2)) (decide (G 0 3)) (decide (G 1 0)) (decide (G 1 2))
      (decide (G 2 0)) (decide (G 2 1)) (decide (G 3 0)) i j = true ↔ G i j := by
    have e1 : G 0 1 ↔ G 2 3 := h3 0 1
    have e2 : G 0 2 ↔ G 1 3 := h3 0 2
    have e3 : G 1 0 ↔ G 3 2 := h3 1 0
    have e4 : G 2 0 ↔ G 3 1 := h3 2 0
    intro i j
    fin_cases i <;> fin_cases j <;> simp [redM, h0, e1, e2, e3, e4]
  rcases redM_key _ _ _ _ _ _ _ _ (fun i j k a b => (hM i k).2 (h1 i j k ((hM i j).1 a) ((hM j k).1 b))) with h | ⟨S, hS, h⟩
  · exact Or.inl fun i j => (hM i j).1 (h i j)
  · refine Or.inr ⟨S, hS, fun i j hij hw hG => ?_⟩
    have := h i j hij hw
    rw [(hM i j).2 hG] at this
    exact Bool.noConfusion this
private theorem UpperTheory.V.Ws.red_eii {Γ K : Type} [Group Γ] [Field K] (r : Γ →* M4 K) (g0 : Γ) (hd : (r g0).IsDiag)
    (hne : ∀ i j, i ≠ j → r g0 i i ≠ r g0 j j) (i : Fin 4) :
    Matrix.single i i (1 : K) ∈ Submodule.span K (Set.range r) := by
  classical
  set W := Submodule.span K (Set.range r) with hW
  have hmem : ∀ g, r g ∈ W := fun g => Submodule.subset_span ⟨g, rfl⟩
  have hone : (1 : M4 K) ∈ W := by
    rw [← map_one r]
    exact hmem 1
  have hmul : ∀ M ∈ W, ∀ N ∈ W, M * N ∈ W := by
    intro M hM N hN
    induction hM using Submodule.span_induction with
    | mem x hx =>
      induction hN using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨a, rfl⟩ := hx
        obtain ⟨b, rfl⟩ := hy
        rw [← map_mul]
        exact hmem _
      | zero => simp
      | add y z _ _ hy hz =>
        rw [mul_add]
        exact add_mem hy hz
      | smul c y _ hy =>
        rw [mul_smul_comm]
        exact Submodule.smul_mem _ c hy
    | zero => simp
    | add x z _ _ hx hz =>
      rw [add_mul]
      exact add_mem hx hz
    | smul c x _ hx =>
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ c hx
  set d : Fin 4 → K := fun k => r g0 k k with hdd
  have hD : r g0 = Matrix.diagonal d := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [d]
    · rw [Matrix.diagonal_apply_ne _ hab]
      exact hd hab
  have key : ∀ s : Finset (Fin 4), i ∉ s →
      Matrix.diagonal (fun k => ∏ j ∈ s, (d k - d j) / (d i - d j)) ∈ W := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · intro _
      simp only [Finset.prod_empty, Matrix.diagonal_one]
      exact hone
    · intro j s hjs ih hi
      have hs : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
      have hfac : (d i - d j)⁻¹ • (r g0 - d j • (1 : M4 K)) =
          Matrix.diagonal (fun k => (d k - d j) / (d i - d j)) := by
        rw [hD]
        ext a b
        by_cases hab : a = b
        · subst hab
          simp [Matrix.one_apply, div_eq_inv_mul]
        · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
      have hprod : Matrix.diagonal (fun k => ∏ j' ∈ insert j s, (d k - d j') / (d i - d j')) =
          Matrix.diagonal (fun k => (d k - d j) / (d i - d j)) *
            Matrix.diagonal (fun k => ∏ j' ∈ s, (d k - d j') / (d i - d j')) := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1
        funext k
        rw [Finset.prod_insert hjs]
      rw [hprod, ← hfac]
      exact hmul _ (Submodule.smul_mem _ _ (Submodule.sub_mem _ (hmem g0) (Submodule.smul_mem _ _ hone))) _ (ih hs)
  have h := key (Finset.univ.erase i) (by simp)
  convert h using 1
  ext a b
  rw [Matrix.diagonal_apply, Matrix.single_apply]
  by_cases hab : a = b
  · subst hab
    by_cases hai : i = a
    · subst hai
      simp only [and_self, if_true]
      rw [Finset.prod_eq_one]
      intro j hj
      exact div_self (sub_ne_zero.2 (hne _ _ (Finset.ne_of_mem_erase hj).symm))
    · simp only [hai, and_self, if_false, if_true]
      exact (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hai, Finset.mem_univ a⟩) (by simp)).symm
  · simp only [hab, if_false]
    split_ifs with h'
    · exact absurd (h'.1.symm.trans h'.2) hab
    · rfl
end

set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
namespace UpperTheory.V.Ws
theorem _root_.solution :
    ∀ {Γ K : Type} [Group Γ] [Field K] (r : Γ →* M4 K) (ν : Γ → K) (g0 : Γ), (∀ g, IsGSp (ν g) (r g)) → (r g0).IsDiag →
      (∀ i j, i ≠ j → r g0 i i ≠ r g0 j j) → (¬ Irr r ↔ ∃ S ∈ redTypes, Supp S r) := by
  intro Γ K _ _ r ν g0 hν hd hne
  obtain ⟨-, h0, h1, h2, h3, -⟩ := geAlg K r ν hν (red_eii r g0 hd hne)
  rw [h3]
  constructor
  · intro h
    obtain ⟨S, hS, h'⟩ := (red_rel (Ge r) h0 h1 h2).resolve_left h
    refine ⟨S, hS, fun g i j hij hw => ?_⟩
    by_contra hn
    exact h' i j hij hw ⟨g, hn⟩
  · rintro ⟨S, hS, h⟩ hall
    obtain ⟨i, j, hij, hw⟩ := redT_ex S hS
    obtain ⟨g, hg⟩ := hall i j
    exact hg (h g i j hij hw)
end UpperTheory.V.Ws
