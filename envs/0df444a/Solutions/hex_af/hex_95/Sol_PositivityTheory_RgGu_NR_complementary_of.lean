-- Prove2me | solution 1 for PositivityTheory.RgGu.NR.complementary_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:19:42.803076+00:00
-- url     : https://prove2.me/submissions/19559c75-cfd4-4ba0-98a7-9232055b0eb8

import Definitions.hex_f0.hex_0f.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_Complementary
import Definitions.hex_e2.hex_c2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SesquilinearFlipConj
import Definitions.hex_7c.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_ComplementaryOf
import Theorems.hex_ea.hex_57.Thm_PositivityTheory_RgGu_NR_Compl_irr_sub
import Theorems.hex_4c.hex_88.Thm_PositivityTheory_RgGu_NR_Compl_irr_nontrivial
import Theorems.hex_28.hex_cc.Thm_PositivityTheory_RgGu_NR_Compl_exists_herm
import Theorems.hex_ce.hex_a4.Thm_PositivityTheory_RgGu_NR_Compl_nondeg
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_dd.hex_18.Thm_GlobalTheory_LocGL_idem_eq_zero_iff
import Theorems.hex_38.hex_0e.Thm_GlobalTheory_LocGL_idem_mem
import Theorems.hex_7b.hex_57.Thm_GlobalTheory_LocGL_idem_of_mem
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.RgGu PositivityTheory.RgGu.NR
open _root_.PositivityTheory.RgGu.NR.Compl
namespace PositivityTheory.RgGu.NR
theorem _root_.solution (h : Signature) : Complementary := by
  intro G V _ _ _ _ _ K₀ hK₀o hK₀c F hF hall h0 s hs
  have hsm : IsSmooth (F 0) := (hall 0 le_rfl).2.1
  have hirr : (F s).IsIrreducible := (hall s hs).2.2.1
  haveI := irr_nontrivial hirr
  obtain ⟨H, hH0, hHh, hHi⟩ := exists_herm (hall s hs).2.2.2
  obtain ⟨B₀, hB₀h, hB₀p, hB₀i⟩ := h0
  have key : ∀ K : Subgroup G, IsOpen (K : Set G) → K ≤ K₀ → fixed (F 0) K ≠ ⊥ →
      (∀ w ∈ fixed (F 0) K, w ≠ 0 → 0 < (H w w).re) ∨ (∀ w ∈ fixed (F 0) K, w ≠ 0 → (H w w).re < 0) := by
    intro K hKo hKle hW
    have hKc : IsCompact (K : Set G) := hK₀c.of_isClosed_subset (Subgroup.isClosed_of_isOpen K hKo) hKle
    set W := fixed (F 0) K with hWdef
    haveI : FiniteDimensional ℂ W := (hall 0 le_rfl).1.2 K hKo hKc
    set e := idem hsm hKc with he
    have hconst : ∀ t, ∀ x ∈ K, F t x = F 0 x := fun t x hx => hF.const t x (hKle hx)
    have hker : ∀ t (C : V →ₗ[ℂ] V →ₛₗ[starRingEnd ℂ] ℂ), (∀ g v w, C (F t g v) (F t g w) = C v w) →
        ∀ y ∈ twKer (F 0) K 1, ∀ w ∈ W, C y w = 0 ∧ C w y = 0 := by
      intro t C hC y hy w hw
      induction hy using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨n, u, rfl⟩ := hx
        have hn : (F 0) (n : G) w = w := GlobalTheory.Parabolic.mem_fixed.1 hw _ n.2
        have hn' : F t (n : G) = F 0 (n : G) := hconst t _ n.2
        simp only [MonoidHom.one_apply, Units.val_one, one_smul, map_sub, LinearMap.sub_apply]
        constructor
        · rw [← hn, ← hn', hC, hn', hn, sub_self]
        · rw [← hn, ← hn', hC, hn', hn, sub_self]
      | zero => simp
      | add x y _ _ hx hy => simp [hx.1, hy.1, hx.2, hy.2]
      | smul c x _ hx => simp [hx.1, hx.2]
    have hsub : ∀ x : V, x - e x ∈ twKer (F 0) K 1 := fun x => by
      rw [← idem_eq_zero_iff hsm hKc, map_sub, idem_of_mem hsm hKc (idem_mem hsm hKc x), sub_self]
    have hleft : ∀ t (C : V →ₗ[ℂ] V →ₛₗ[starRingEnd ℂ] ℂ), (∀ g v w, C (F t g v) (F t g w) = C v w) →
        ∀ x, ∀ w ∈ W, C (e x) w = C x w ∧ C w (e x) = C w x := by
      intro t C hC x w hw
      obtain ⟨h1, h2⟩ := hker t C hC _ (hsub x) w hw
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h1
      rw [map_sub, sub_eq_zero] at h2
      exact ⟨h1.symm, h2.symm⟩
    let T : ℝ → G → Module.End ℂ W := fun t g =>
      (e ∘ₗ (F t g) ∘ₗ W.subtype).codRestrict W (fun v => idem_mem hsm hKc _)
    have hT : ∀ t g (v : W), ((T t g v : W) : V) = e (F t g v) := fun _ _ _ => rfl
    have hinvW : ∀ t (C : V →ₗ[ℂ] V →ₛₗ[starRingEnd ℂ] ℂ), (∀ g v w, C (F t g v) (F t g w) = C v w) →
        ∀ (g : G) (v w : W), resF C W (T t g v) w = resF C W v (T t g⁻¹ w) := by
      intro t C hC g v w
      simp only [resF_apply, hT]
      rw [(hleft t C hC _ w w.2).1, (hleft t C hC _ v v.2).2]
      conv_lhs => rw [← hC g⁻¹]
      rw [← Module.End.mul_apply (F t g⁻¹), ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    have hcont : ∀ (g : G) (w : W) (l : Module.Dual ℂ W), Continuous fun t => l (T t g w) := by
      intro g w l
      obtain ⟨m, r, u, hu⟩ := hF.expo g w
      have e1 : ∀ t, T t g w = ∑ i, ((Real.exp (r i * t) : ℝ) : ℂ) • (⟨e (u i), idem_mem hsm hKc _⟩ : W) := by
        intro t
        apply Subtype.ext
        rw [hT, hu t, map_sum, Submodule.coe_sum]
        simp only [map_smul, Submodule.coe_smul]
      simp_rw [e1, map_sum, map_smul, smul_eq_mul]
      refine continuous_finset_sum _ fun i _ => Continuous.mul ?_ continuous_const
      exact Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hsimple : ∀ t, 0 ≤ t → ∀ U : Submodule ℂ W, (∀ g, ∀ w ∈ U, T t g w ∈ U) → U = ⊥ ∨ U = ⊤ := by
      intro t ht U hU
      by_cases hU0 : U = ⊥
      · exact Or.inl hU0
      right
      obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
      let S : Submodule ℂ V := Submodule.span ℂ (Set.range fun g => F t g u)
      have hS : ∀ g, ∀ x ∈ S, F t g x ∈ S := by
        intro g x hx
        induction hx using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨g', rfl⟩ := hy
          exact Submodule.subset_span ⟨g * g', by simp only [map_mul, Module.End.mul_apply]⟩
        | zero => simp
        | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
        | smul c x _ hx => rw [map_smul]; exact S.smul_mem c hx
      have hSt : S = ⊤ := by
        rcases irr_sub (hall t ht).2.2.1 S hS with h1 | h1
        · exfalso
          apply hu0
          apply Subtype.ext
          have : ((u : W) : V) ∈ S := Submodule.subset_span ⟨1, by simp⟩
          rw [h1, Submodule.mem_bot] at this
          simpa using this
        · exact h1
      have hmem : ∀ x ∈ S, (⟨e x, idem_mem hsm hKc x⟩ : W) ∈ U := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨g, rfl⟩ := hy
          exact hU g u huU
        | zero =>
          convert U.zero_mem using 1
          exact Subtype.ext (by simp)
        | add x y _ _ hx hy =>
          have : (⟨e (x + y), idem_mem hsm hKc _⟩ : W) = ⟨e x, idem_mem hsm hKc _⟩ + ⟨e y, idem_mem hsm hKc _⟩ :=
            Subtype.ext (by simp)
          rw [this]; exact U.add_mem hx hy
        | smul c x _ hx =>
          have : (⟨e (c • x), idem_mem hsm hKc _⟩ : W) = c • ⟨e x, idem_mem hsm hKc _⟩ := Subtype.ext (by simp)
          rw [this]; exact U.smul_mem c hx
      refine eq_top_iff.2 fun w _ => ?_
      have hw : (⟨e w, idem_mem hsm hKc _⟩ : W) = w := Subtype.ext (idem_of_mem hsm hKc w.2)
      rw [← hw]
      exact hmem w (hSt ▸ Submodule.mem_top)
    haveI : Nontrivial W := (Submodule.nontrivial_iff_ne_bot).2 hW
    have hresne : ∀ t (C : V →ₗ[ℂ] V →ₛₗ[starRingEnd ℂ] ℂ), (∀ g v w, C (F t g v) (F t g w) = C v w) →
        (F t).IsIrreducible → C ≠ 0 → resF C W ≠ 0 := by
      intro t C hCi hi hC0 h0'
      obtain ⟨w, hw0⟩ := exists_ne (0 : W)
      obtain ⟨x, hx⟩ := nondeg hi C hC0 hCi w (fun e0 => hw0 (Subtype.ext e0))
      apply hx
      rw [← (hleft t C hCi x w w.2).2]
      have := congrArg (fun f => f w ⟨e x, idem_mem hsm hKc x⟩) h0'
      simpa using this
    have hforms : ∀ t, 0 ≤ t → ∃ C : W →ₗ[ℂ] W →ₛₗ[starRingEnd ℂ] ℂ, C ≠ 0 ∧
        (∀ v w, C w v = starRingEnd ℂ (C v w)) ∧ ∀ g v w, C (T t g v) w = C v (T t g⁻¹ w) := by
      intro t ht
      obtain ⟨C, hC0, hCh, hCi⟩ := exists_herm (hall t ht).2.2.2
      exact ⟨resF C W, hresne t C hCi (hall t ht).2.2.1 hC0, fun v w => hCh v w, hinvW t C hCi⟩
    have hpos0 : ∃ C : W →ₗ[ℂ] W →ₛₗ[starRingEnd ℂ] ℂ, (∀ v w, C w v = starRingEnd ℂ (C v w)) ∧
        (∀ v, v ≠ 0 → 0 < (C v v).re) ∧ ∀ g v w, C (T 0 g v) w = C v (T 0 g⁻¹ w) :=
      ⟨resF B₀ W, fun v w => hB₀h v w, fun v hv => hB₀p v (fun e0 => hv (Subtype.ext e0)), hinvW 0 B₀ hB₀i⟩
    rcases h G W (fun g => g⁻¹) T (fun i w l => hcont i w l) hsimple hforms hpos0 inv_surjective s hs (resF H W)
        (hresne s H hHi hirr hH0) (fun v w => hHh v w) (hinvW s H hHi) with h1 | h1
    · exact Or.inl fun w hw hw0 => h1 ⟨w, hw⟩ (fun e0 => hw0 (congrArg Subtype.val e0))
    · exact Or.inr fun w hw hw0 => h1 ⟨w, hw⟩ (fun e0 => hw0 (congrArg Subtype.val e0))
  obtain ⟨v₁, hv₁⟩ := exists_ne (0 : V)
  have hopen : ∀ v : V, IsOpen ((stabG (F 0) v : Subgroup G) : Set G) := fun v => hsm v
  let K₁ : Subgroup G := K₀ ⊓ stabG (F 0) v₁
  have hK₁o : IsOpen (K₁ : Set G) := hK₀o.inter (hopen v₁)
  have hv₁K : ∀ K : Subgroup G, K ≤ K₁ → v₁ ∈ fixed (F 0) K :=
    fun K hK => GlobalTheory.Parabolic.mem_fixed.2 fun g hg => (hK hg).2
  have hne : ∀ K : Subgroup G, K ≤ K₁ → fixed (F 0) K ≠ ⊥ := fun K hK h' => by
    have := hv₁K K hK
    rw [h', Submodule.mem_bot] at this
    exact hv₁ this
  have hloc : ∀ v : V, v ≠ 0 → ((0 < (H v₁ v₁).re → 0 < (H v v).re) ∧ ((H v₁ v₁).re < 0 → (H v v).re < 0)) := by
    intro v hv
    let Kv : Subgroup G := K₁ ⊓ stabG (F 0) v
    have hKvo : IsOpen (Kv : Set G) := hK₁o.inter (hopen v)
    have hvK : v ∈ fixed (F 0) Kv := GlobalTheory.Parabolic.mem_fixed.2 fun g hg => hg.2
    rcases key Kv hKvo (inf_le_left.trans inf_le_left) (hne Kv inf_le_left) with h1 | h1
    · have a := h1 v hvK hv
      have b := h1 v₁ (hv₁K Kv inf_le_left) hv₁
      exact ⟨fun _ => a, fun hb => absurd b (not_lt.2 hb.le)⟩
    · have a := h1 v hvK hv
      have b := h1 v₁ (hv₁K Kv inf_le_left) hv₁
      exact ⟨fun hb => absurd b (not_lt.2 hb.le), fun _ => a⟩
  rcases key K₁ hK₁o inf_le_left (hne K₁ le_rfl) with h1 | h1
  · have hp := h1 v₁ (hv₁K K₁ le_rfl) hv₁
    exact ⟨H, fun v w => hHh v w, fun v hv => (hloc v hv).1 hp, hHi⟩
  · have hn := h1 v₁ (hv₁K K₁ le_rfl) hv₁
    refine ⟨-H, fun v w => ?_, fun v hv => ?_, fun g v w => ?_⟩
    · simp [hHh v w]
    · have := (hloc v hv).2 hn
      simp only [LinearMap.neg_apply, Complex.neg_re]
      linarith
    · simp [hHi]
end PositivityTheory.RgGu.NR
