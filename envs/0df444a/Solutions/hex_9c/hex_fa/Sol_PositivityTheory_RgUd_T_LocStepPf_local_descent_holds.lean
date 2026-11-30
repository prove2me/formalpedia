-- Prove2me | solution 1 for PositivityTheory.RgUd.T.LocStepPf.local_descent_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:51:34.274129+00:00
-- url     : https://prove2.me/submissions/c38dcb4d-b7e2-4bc7-85b3-4fdb5da92453

import Definitions.hex_4d.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_LocStep
import Definitions.hex_52.hex_94.Def_GroundTheory_AutomorphicForms_WhittakerDistribution
import Definitions.hex_2b.hex_d2.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_LocalContinuity_LocalDescentHolds
import Theorems.hex_fb.hex_df.Thm_PositivityTheory_RgUd_T_LocStepPf_continuous_pZ
import Theorems.hex_5d.hex_5f.Thm_PositivityTheory_RgUd_T_LocStepPf_isClosed_Bz
import Theorems.hex_25.hex_77.Thm_PositivityTheory_RgUd_T_LocStepPf_pZ_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_07.hex_c4.Thm_GroundTheory_Automorphic_Whittaker_GoodPiece_smul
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
namespace PositivityTheory.RgUd.T.LocStepPf
open PositivityTheory.RgUd.T
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : ℕ}
private theorem mem_iff_lemma {X : Type} [TopologicalSpace X] (U : Set X) (F : X → ℂ) :
    F ∈ supportedIn U ↔ (IsLocallyConstant F ∧ HasCompactSupport F) ∧ Function.support F ⊆ U :=
  Iff.rfl
private theorem isLocallyConstant_indicator_one_of_isClopen {X : Type} [TopologicalSpace X] {s : Set X} (hs : IsClopen s) :
    IsLocallyConstant (s.indicator (1 : X → ℂ)) := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun x => ?_
  by_cases hx : x ∈ s
  · exact ⟨s, hs.isOpen, hx, fun y hy => by simp [Set.indicator_apply, hx, hy]⟩
  · refine ⟨sᶜ, hs.isClosed.isOpen_compl, hx, fun y hy => ?_⟩
    have hy' : y ∉ s := hy
    simp [Set.indicator_apply, hx, hy']
private theorem mul_indicator_mem_supportedIn_of_isClopen {X : Type} [TopologicalSpace X] {U s : Set X} (hs : IsClopen s)
    {F : X → ℂ} (hF : F ∈ supportedIn U) : F * s.indicator 1 ∈ supportedIn U := by
  rw [mem_iff_lemma] at hF ⊢
  obtain ⟨⟨hlc, hcs⟩, hsub⟩ := hF
  exact ⟨⟨hlc.mul (isLocallyConstant_indicator_one_of_isClopen hs), hcs.mul_right⟩, (Function.support_mul_subset_left _ _).trans hsub⟩
end PositivityTheory.RgUd.T.LocStepPf
end
end

set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker Set
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.LocStepPf
open PositivityTheory.RgUd.T
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : ℕ}
namespace PositivityTheory.RgUd.T.LocStepPf
theorem _root_.solution : LocStep (k := k) := by
  classical
  unfold LocStep Kills
  intro m Z hCR ξ hsupp hinv hfib f hf
  haveI : NonarchimedeanRing k := by
    convert! (ValuativeRel.nonarchimedeanRing k)
    exact Valuation.toTopologicalSpace_eq _
  have hbasis : TopologicalSpace.IsTopologicalBasis
      {s : Set (Fin (2 * m + 1) × Fin (Module.finrank k Z) → k) | IsClopen s} :=
    loc_compact_Haus_tot_disc_of_zero_dim
  obtain ⟨q, hq_def⟩ : ∃ q : Sp k m → (Fin (2 * m + 1) × Fin (Module.finrank k Z) → k),
      q = fun p => pZ Z p.1 := ⟨_, rfl⟩
  have hq : Continuous q := by rw [hq_def]; exact (continuous_pZ Z).comp continuous_fst
  obtain ⟨⟨hflc, hfcs⟩, hfsub⟩ := (mem_iff_lemma _ _).1 hf
  have hfS : f ∈ supportedIn (univ : Set (Sp k m)) :=
    (mem_iff_lemma _ _).2 ⟨⟨hflc, hfcs⟩, subset_univ _⟩
  have hloc : ∀ y, ∃ O : Set (Fin (2 * m + 1) × Fin (Module.finrank k Z) → k), IsOpen O ∧ y ∈ O ∧
      ∀ W, IsClopen W → W ⊆ O → ξ (f * (q ⁻¹' W).indicator 1) = 0 := by
    intro y
    obtain ⟨A, hA⟩ : ∃ A : Set (Sp k m → ℂ), A = {F | (∃ g ∈ Gz Z, ∃ h ∈ supportedIn (univ : Set (Sp k m)),
        F = h - fun p => h (act g p)) ∨ (F ∈ supportedIn (univ : Set (Sp k m)) ∧
        ∀ p ∈ (Bz Z ∩ pZ Z ⁻¹' {y}) ×ˢ (univ : Set (Fin m → k)), F p = 0)} := ⟨_, rfl⟩
    have hfJ : f ∈ Submodule.span ℂ A := by
      rcases hfib y with ⟨c, hcZ, hc⟩ | hB
      · refine Submodule.subset_span ?_
        rw [hA, Set.mem_setOf_eq]
        refine Or.inr ⟨hfS, fun p hp => ?_⟩
        by_contra hne
        have hpU := hfsub (Function.mem_support.mpr hne)
        have hZN : p.1 ∈ ZN Z := by
          simp only [ZN, Set.mem_setOf_eq]
          exact ⟨c, hcZ, hc p.1 hp.1.1 hp.1.2⟩
        exact (show p.1 ∉ ZN Z from hpU.2) hZN
      · by_contra hnot
        obtain ⟨l, hlf, hlJ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
        have hz : ∀ F ∈ Submodule.span ℂ A, l F = 0 := by
          intro F hF
          have h1 := Submodule.mem_map_of_mem (f := l) hF
          rw [hlJ] at h1
          exact (Submodule.mem_bot ℂ).1 h1
        apply hlf
        refine hB l ?_ ?_ f ((mem_iff_lemma _ _).2 ⟨⟨hflc, hfcs⟩, fun p hp => (hfsub hp).1⟩)
        · intro F hF hvan
          exact hz F (Submodule.subset_span (by rw [hA, Set.mem_setOf_eq]; exact Or.inr ⟨hF, hvan⟩))
        · intro g hg F hF
          have h1 := hz _ (Submodule.subset_span
            (by rw [hA, Set.mem_setOf_eq]; exact Or.inl ⟨g, hg, F, hF, rfl⟩))
          rw [map_sub, sub_eq_zero] at h1
          exact h1.symm
    have hP : ∀ F ∈ Submodule.span ℂ A, ∃ O : Set (Fin (2 * m + 1) × Fin (Module.finrank k Z) → k),
        IsOpen O ∧ y ∈ O ∧ ∀ W, IsClopen W → W ⊆ O → ξ (F * (q ⁻¹' W).indicator 1) = 0 := by
      intro F hF
      induction hF using Submodule.span_induction with
      | mem F hF =>
        rw [hA, Set.mem_setOf_eq] at hF
        rcases hF with ⟨g, hg, h, hh, rfl⟩ | ⟨hrS, hvan⟩
        · refine ⟨univ, isOpen_univ, mem_univ _, fun W hW _ => ?_⟩
          have hqa : ∀ p, q (act g p) = q p := by
            intro p; rw [hq_def]; exact pZ_conj Z hg p.1
          set φ : Sp k m → ℂ := (q ⁻¹' W).indicator 1 with hφ
          have hφa : ∀ p, φ (act g p) = φ p := by
            intro p; simp only [hφ, Set.indicator_apply, Set.mem_preimage, hqa, Pi.one_apply]
          have hsplit : (h - fun p => h (act g p)) * φ = h * φ - fun p => (h * φ) (act g p) := by
            funext p
            simp only [Pi.mul_apply, Pi.sub_apply, hφa]
            ring
          rw [hsplit, map_sub, hinv g hg _ (mul_indicator_mem_supportedIn_of_isClopen (hW.preimage hq) hh), sub_self]
        · obtain ⟨⟨hrlc, hrcs⟩, -⟩ := (mem_iff_lemma _ _).1 hrS
          have hsuppc : IsClosed (Function.support F) := by
            have h1 := (hrlc.isOpen_fiber 0).isClosed_compl
            have h2 : Function.support F = {x | F x = 0}ᶜ := by ext x; simp
            rw [h2]; exact h1
          have hKc : IsCompact (Function.support F ∩ (Bz Z ×ˢ (univ : Set (Fin m → k)))) :=
            IsCompact.of_isClosed_subset hrcs (hsuppc.inter ((isClosed_Bz Z).prod isClosed_univ))
              (inter_subset_left.trans (subset_tsupport F))
          have hKq := (hKc.image hq).isClosed
          refine ⟨(q '' (Function.support F ∩ (Bz Z ×ˢ (univ : Set (Fin m → k)))))ᶜ,
            hKq.isOpen_compl, ?_, fun W hW hWO => ?_⟩
          · rintro ⟨p, ⟨hpF, hpB⟩, hpy⟩
            refine (Function.mem_support.mp hpF) (hvan p ⟨⟨hpB.1, ?_⟩, mem_univ _⟩)
            rw [Set.mem_preimage, Set.mem_singleton_iff, ← hpy, hq_def]
          · refine hsupp _ (mul_indicator_mem_supportedIn_of_isClopen (hW.preimage hq) hrS) (fun p hp => ?_)
            by_cases hpW : q p ∈ W
            · have h0 : F p = 0 := by
                by_contra hne
                exact hWO hpW ⟨p, ⟨hne, hp⟩, rfl⟩
              simp [h0]
            · simp [Set.indicator_apply, hpW]
      | zero => exact ⟨univ, isOpen_univ, mem_univ _, fun W _ _ => by simp⟩
      | add F F' _ _ hF hF' =>
        obtain ⟨O, hO, hyO, hOW⟩ := hF
        obtain ⟨O', hO', hyO', hOW'⟩ := hF'
        exact ⟨O ∩ O', hO.inter hO', ⟨hyO, hyO'⟩, fun W hW hWO => by
          rw [add_mul, map_add, hOW W hW (hWO.trans inter_subset_left),
            hOW' W hW (hWO.trans inter_subset_right), add_zero]⟩
      | smul a F _ hF =>
        obtain ⟨O, hO, hyO, hOW⟩ := hF
        exact ⟨O, hO, hyO, fun W hW hWO => by rw [smul_mul_assoc, map_smul, hOW W hW hWO, smul_zero]⟩
    exact hP f hfJ
  choose O hO hyO hOW using hloc
  have hV : ∀ y, ∃ V : Set (Fin (2 * m + 1) × Fin (Module.finrank k Z) → k),
      IsClopen V ∧ y ∈ V ∧ V ⊆ O y := fun y => by
    obtain ⟨V, hVB, hyV, hVO⟩ := hbasis.exists_subset_of_mem_open (hyO y) (hO y)
    exact ⟨V, hVB, hyV, hVO⟩
  choose V hVc hyV hVO using hV
  have hunion : ∀ B1 B2 : Set (Fin (2 * m + 1) × Fin (Module.finrank k Z) → k), IsClopen B1 →
      (∀ W, IsClopen W → W ⊆ B1 → ξ (f * (q ⁻¹' W).indicator 1) = 0) →
      (∀ W, IsClopen W → W ⊆ B2 → ξ (f * (q ⁻¹' W).indicator 1) = 0) →
      ∀ W, IsClopen W → W ⊆ B1 ∪ B2 → ξ (f * (q ⁻¹' W).indicator 1) = 0 := by
    intro B1 B2 hB1 hQ1 hQ2 W hW hWB
    have hsplit : f * (q ⁻¹' W).indicator 1 =
        f * (q ⁻¹' (W ∩ B1)).indicator 1 + f * (q ⁻¹' (W \ B1)).indicator 1 := by
      funext p
      by_cases h1 : q p ∈ W <;> by_cases h2 : q p ∈ B1 <;> simp [Set.indicator_apply, h1, h2]
    rw [hsplit, map_add, hQ1 _ (hW.inter hB1) inter_subset_right,
      hQ2 _ (hW.diff hB1) (fun z hz => (hWB hz.1).resolve_left hz.2), add_zero]
  have hfin : ∀ t : Finset (Fin (2 * m + 1) × Fin (Module.finrank k Z) → k),
      IsClopen (⋃ i ∈ t, V i) ∧
      ∀ W, IsClopen W → W ⊆ ⋃ i ∈ t, V i → ξ (f * (q ⁻¹' W).indicator 1) = 0 := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      have he : (⋃ i ∈ (∅ : Finset (Fin (2 * m + 1) × Fin (Module.finrank k Z) → k)), V i) = ∅ := by
        ext z; simp
      rw [he]
      refine ⟨isClopen_empty, fun W _ hW => ?_⟩
      have hW0 : W = ∅ := Set.subset_empty_iff.mp hW
      subst hW0
      have h0 : f * (q ⁻¹' (∅ : Set (Fin (2 * m + 1) × Fin (Module.finrank k Z) → k))).indicator 1 = 0 := by
        funext p; simp
      rw [h0, map_zero]
    | insert a s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact ⟨(hVc a).union ih.1, hunion _ _ (hVc a)
        (fun W hW hWV => hOW a W hW (hWV.trans (hVO a))) ih.2⟩
  obtain ⟨t, ht⟩ := (IsCompact.image hfcs hq).elim_finite_subcover V (fun y => (hVc y).isOpen)
    (fun z _ => mem_iUnion.2 ⟨z, hyV z⟩)
  obtain ⟨hc, hQt⟩ := hfin t
  have heq : f * (q ⁻¹' (⋃ i ∈ t, V i)).indicator 1 = f := by
    funext p
    by_cases hp : f p = 0
    · simp [hp]
    · have hmem : q p ∈ ⋃ i ∈ t, V i := ht ⟨p, subset_tsupport f (Function.mem_support.mpr hp), rfl⟩
      rw [Pi.mul_apply, Set.indicator_of_mem (show p ∈ q ⁻¹' (⋃ i ∈ t, V i) from hmem),
        Pi.one_apply, mul_one]
  rw [← heq]
  exact hQt _ hc subset_rfl
end PositivityTheory.RgUd.T.LocStepPf
