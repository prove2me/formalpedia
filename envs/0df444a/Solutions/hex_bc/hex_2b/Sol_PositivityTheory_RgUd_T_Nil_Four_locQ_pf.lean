-- Prove2me | solution 1 for PositivityTheory.RgUd.T.Nil.Four.locQ_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:48:29.355393+00:00
-- url     : https://prove2.me/submissions/65abd15c-c269-4a08-86ff-80be985d9fd2

import Definitions.hex_0d.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_BaseP
import Definitions.hex_52.hex_94.Def_GroundTheory_AutomorphicForms_WhittakerDistribution
import Definitions.hex_83.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_ContinuousQZ
import Theorems.hex_fd.hex_f1.Thm_PositivityTheory_RgUd_T_Nil_Four_continuous_qZ
import Theorems.hex_f9.hex_ac.Thm_PositivityTheory_RgUd_T_Nil_Four_isClosed_Bz
import Theorems.hex_ee.hex_4c.Thm_PositivityTheory_RgUd_T_Nil_Four_qZ_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_5b.hex_b2.Thm_GroundTheory_Automorphic_Whittaker_mem_of_forall_fiber
import Theorems.hex_de.hex_45.Thm_GroundTheory_Automorphic_Whittaker_mem_supportedIn
import Theorems.hex_f1.hex_31.Thm_GroundTheory_Automorphic_Whittaker_transl_apply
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
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Whittaker.transl_apply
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
open Matrix GroundTheory.Automorphic.Whittaker Set
namespace PositivityTheory.RgUd.T.Nil.Four
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : ℕ}
private theorem exists_term_d_sub_termMap_mem {X : Type} [TopologicalSpace X] {A : Set X} (hA : IsClopen A) {f : X → ℂ}
    (hf : f ∈ supportedIn (univ : Set X)) :
    (fun x => A.indicator 1 x * f x) ∈ supportedIn (univ : Set X) := by
  rw [mem_supportedIn] at hf ⊢
  obtain ⟨hlc, -⟩ := hf
  have hlc' : IsLocallyConstant f ∧ HasCompactSupport f := hlc
  refine ⟨?_, subset_univ _⟩
  have hi : IsLocallyConstant (A.indicator (1 : X → ℂ)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases hx : x ∈ A
    · filter_upwards [hA.isOpen.mem_nhds hx] with y hy
      simp [Set.indicator_of_mem hy, Set.indicator_of_mem hx]
    · filter_upwards [hA.isClosed.isOpen_compl.mem_nhds hx] with y hy
      simp [Set.indicator_of_notMem hy, Set.indicator_of_notMem hx]
  exact ⟨hi.mul hlc'.1, HasCompactSupport.mul_left hlc'.2⟩
end PositivityTheory.RgUd.T.Nil.Four
end
end

set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker Set
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Four
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : ℕ}
namespace PositivityTheory.RgUd.T.Nil.Four
theorem _root_.solution : LocQ (k := k) := by
  intro n Z hCR hfib ξ hsupp hinv f hf
  haveI : TotallyDisconnectedSpace k := totallyDisconnectedSpace_localField
  let W : Submodule ℂ (Sp k n → ℂ) :=
    { carrier := {w | ∀ V : Set (Fin (Module.finrank k Z) → k), IsClopen V →
        ξ (fun x => ((fun q : Sp k n => qZ Z q.1) ⁻¹' V).indicator 1 x * w x) = 0}
      add_mem' := by
        intro a b ha hb V hV
        have e : (fun x => ((fun q : Sp k n => qZ Z q.1) ⁻¹' V).indicator 1 x * (a + b) x) =
            (fun x => ((fun q : Sp k n => qZ Z q.1) ⁻¹' V).indicator 1 x * a x) +
              (fun x => ((fun q : Sp k n => qZ Z q.1) ⁻¹' V).indicator 1 x * b x) := by
          funext x
          simp only [Pi.add_apply]
          ring
        rw [e, map_add, ha V hV, hb V hV, add_zero]
      zero_mem' := by
        intro V hV
        simp only [Pi.zero_apply, mul_zero]
        exact map_zero ξ
      smul_mem' := by
        intro c a ha V hV
        have e : (fun x => ((fun q : Sp k n => qZ Z q.1) ⁻¹' V).indicator 1 x * (c • a) x) =
            c • (fun x => ((fun q : Sp k n => qZ Z q.1) ⁻¹' V).indicator 1 x * a x) := by
          funext x
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
        rw [e, map_smul, ha V hV, smul_zero] }
  have hp : Continuous (fun q : Sp k n => qZ Z q.1) := (continuous_qZ Z).comp continuous_fst
  have hC : IsClosed (Bz Z ×ˢ (univ : Set (Fin n → k))) := (isClosed_Bz Z).prod isClosed_univ
  have hf' : f ∈ supportedIn (univ : Set (Sp k n)) := by
    rw [mem_supportedIn] at hf ⊢
    exact ⟨hf.1, subset_univ _⟩
  have h1 : supportedIn (univ : Set (Sp k n)) ⊓ vanishingOn (Bz Z ×ˢ (univ : Set (Fin n → k))) ≤ W := by
    intro w hw
    rw [Submodule.mem_inf] at hw
    intro V hV
    refine hsupp _ (exists_term_d_sub_termMap_mem (hV.preimage hp) hw.1) ?_
    intro x hx
    have : w x = 0 := hw.2 x hx
    simp [this]
  have h2 : ∀ V : Set (Fin (Module.finrank k Z) → k), IsClopen V → ∀ w ∈ W,
      (fun x => ((fun q : Sp k n => qZ Z q.1) ⁻¹' V).indicator 1 x * w x) ∈ W := by
    intro V hV w hw V' hV'
    have := hw (V ∩ V') (hV.inter hV')
    convert this using 2
    funext x
    by_cases ha : qZ Z x.1 ∈ V <;> by_cases hb : qZ Z x.1 ∈ V' <;> simp [Set.indicator, ha, hb]
  have hfW : f ∈ W := by
    refine mem_of_forall_fiber hC hp h1 h2 hf' ?_
    intro y
    by_contra hny
    obtain ⟨l, hlf, hlM⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hny inferInstance
    have hl0 : ∀ m ∈ W ⊔ supportedIn (univ : Set (Sp k n)) ⊓
        vanishingOn (Bz Z ×ˢ (univ : Set (Fin n → k)) ∩ (fun q : Sp k n => qZ Z q.1) ⁻¹' {y}), l m = 0 := by
      intro m hm
      have hm' : l m ∈ Submodule.map l (W ⊔ supportedIn (univ : Set (Sp k n)) ⊓
          vanishingOn (Bz Z ×ˢ (univ : Set (Fin n → k)) ∩ (fun q : Sp k n => qZ Z q.1) ⁻¹' {y})) :=
        Submodule.mem_map_of_mem hm
      rw [hlM] at hm'
      simpa using hm'
    apply hlf
    refine hfib y l ?_ ?_ f hf
    · intro g hg hgv
      apply hl0
      refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨hg, ?_⟩)
      intro x hx
      apply hgv x
      show x ∈ (Bz Z ∩ qZ Z ⁻¹' {y}) ×ˢ (univ : Set (Fin n → k))
      exact ⟨⟨hx.1.1, hx.2⟩, trivial⟩
    · intro g hg h hh
      have hd : (fun q => h (act g q)) - h ∈ W := by
        intro V hV
        have hc := exists_term_d_sub_termMap_mem (hV.preimage hp) hh
        have e : (fun x => ((fun q : Sp k n => qZ Z q.1) ⁻¹' V).indicator 1 x *
              ((fun q => h (act g q)) - h) x) =
            (fun q => (fun x => ((fun q : Sp k n => qZ Z q.1) ⁻¹' V).indicator 1 x * h x) (act g q)) -
              (fun x => ((fun q : Sp k n => qZ Z q.1) ⁻¹' V).indicator 1 x * h x) := by
          funext x
          have hpx : qZ Z (act g x).1 = qZ Z x.1 := qZ_conj Z hg x.1
          by_cases ha : qZ Z x.1 ∈ V
          · have ha' : qZ Z (act g x).1 ∈ V := by
              rw [hpx]
              exact ha
            simp [Set.indicator, ha, ha']
          · have ha' : qZ Z (act g x).1 ∉ V := by
              rw [hpx]
              exact ha
            simp [Set.indicator, ha, ha']
        rw [e, map_sub, hinv g hg _ hc, sub_self]
      have hd' := hl0 _ (Submodule.mem_sup_left hd)
      rw [map_sub, sub_eq_zero] at hd'
      exact hd'
  have := hfW univ isClopen_univ
  simpa using this
end PositivityTheory.RgUd.T.Nil.Four
