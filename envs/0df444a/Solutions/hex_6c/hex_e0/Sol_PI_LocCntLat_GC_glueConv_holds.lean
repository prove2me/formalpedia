-- Prove2me | solution 1 for PI.LocCntLat.GC.glueConv_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:37:03.161219+00:00
-- url     : https://prove2.me/submissions/9d541bee-b5f2-4a9a-b6c2-f80b9858430e

import Definitions.hex_52.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SharpDualSpans_GlueConvA
import Definitions.hex_58.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SharpDualSpans_GlueConvPf
import Theorems.hex_15.hex_10.Thm_PI_LocCntLat_GC_ddMk_add
import Theorems.hex_98.hex_64.Thm_PI_LocCntLat_GC_ddMk_smul
import Theorems.hex_4d.hex_01.Thm_PI_LocCntLat_GC_ddMk_zero
import Theorems.hex_9d.hex_8e.Thm_PI_LocCntLat_GC_dwMk_add
import Theorems.hex_bf.hex_f7.Thm_PI_LocCntLat_GC_dwMk_smul
import Theorems.hex_b7.hex_6f.Thm_PI_LocCntLat_GC_dwMk_zero
import Theorems.hex_2c.hex_b5.Thm_PI_LocCntLat_GC_ddMk_eq_zero
import Theorems.hex_00.hex_ba.Thm_PI_LocCntLat_GC_dwMk_eq_zero
import Theorems.hex_00.hex_4e.Thm_PI_LocCntLat_GC_exists_rep
import Theorems.hex_c3.hex_d5.Thm_P2M_PI_LocCntLat_GC_exists_rep__ba88eec49911
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ae.hex_b1.Thm_Formalism_L2_SG_LsDatumA_h_sub_left
import Theorems.hex_88.hex_43.Thm_Formalism_L2_SG_LsDatumA_isCompl_span_perp
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_51.hex_05.Thm_PI_LocCntLat_GC_dual_mem_sharp
import Theorems.hex_9f.hex_40.Thm_PI_LocCntLat_GC_exists_dual
import Theorems.hex_4a.hex_23.Thm_PI_LocCntLat_GC_linIndep_of_gram
import Theorems.hex_67.hex_3c.Thm_PI_LocCntLat_GC_mem_MMo_of_dual
import Theorems.hex_f6.hex_28.Thm_PI_LocCntLat_GC_sharp_le_span_dual
import Theorems.hex_cd.hex_11.Thm_PI_LocCntLat_GE_dwMk_eq_iff
import Theorems.hex_b3.hex_0d.Thm_PI_LocCntLat_GE_h_expand
import Theorems.hex_18.hex_95.Thm_PI_LocCntLat_GE_hermSp_W0_eq_perp_span_range_MMfam
import Theorems.hex_aa.hex_af.Thm_PI_LocCntLat_GE_hermitian_W0_orthogonal_span
import Theorems.hex_cd.hex_78.Thm_PI_LocCntLat_GE_hermitian_span_orthogonal_W0
import Theorems.hex_29.hex_fb.Thm_PI_LocCntLat_GE_mem_spanE_of_mem_MMo
import Theorems.hex_61.hex_41.Thm_PI_LocHerm_Glue_h_sub_left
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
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
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Matrix
open PI PI.LocCntLat PI.LocCntLat.GC
open PI.LocCntLat.GE
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
namespace PI.LocCntLat.GC
theorem _root_.solution (M : Model F E) (r : ℕ) : GlueConv M r := by
  intro hOK V _ _ H t hG hMI N hNW hNfg hNspan hNint η hη
  set U := Submodule.span E (Set.range (H.MMfam t)) with hUdef
  have hU : IsCompl U (H.perp U) := isCompl_span_perp H (H.MMfam t) hG
  have hW : H.W0 t.f t.f' = H.perp U := hermSp_W0_eq_perp_span_range_MMfam H t
  have hdis : ∀ x, x ∈ U → x ∈ H.W0 t.f t.f' → x = 0 := by
    intro x h1 h2; rw [hW] at h2; exact (Submodule.disjoint_def.1 hU.disjoint) x h1 h2
  have hdec : ∀ x : V, ∃ m ∈ U, ∃ w ∈ H.W0 t.f t.f', m + w = x := by
    intro x
    have hx : x ∈ U ⊔ H.perp U := by rw [hU.sup_eq_top]; trivial
    rw [← hW] at hx
    exact Submodule.mem_sup.1 hx
  have huniq : ∀ {m m' w w' : V}, m ∈ U → m' ∈ U → w ∈ H.W0 t.f t.f' → w' ∈ H.W0 t.f t.f' →
      m + w = m' + w' → m = m' ∧ w = w' := by
    intro m m' w w' hm hm' hw hw' he
    have e1 : m - m' = w' - w := by rw [sub_eq_sub_iff_add_eq_add, he, add_comm]
    have h0 : m - m' = 0 := hdis _ (Submodule.sub_mem _ hm hm') (by rw [e1]; exact Submodule.sub_mem _ hw' hw)
    have hmm : m = m' := sub_eq_zero.1 h0
    refine ⟨hmm, ?_⟩
    rw [hmm] at he; exact add_left_cancel he
  have hMMs : ∀ m ∈ MMo H t, m ∈ MMsharp H t := fun m hm =>
    ⟨mem_spanE_of_mem_MMo H t hm, fun m' hm' => hMI m hm m' hm'⟩
  have hNs : ∀ n ∈ N, n ∈ ThSharp H t N := fun n hn => ⟨hNW hn, fun n' hn' => hNint n hn n' hn'⟩

  let Λ : Submodule M.L.O V :=
    { carrier := {x | ∃ (m : ↥(MMsharp H t)) (w : ↥(ThSharp H t N)),
        η (ddMk H t m) = dwMk H t N w ∧ (m : V) + w = x}
      add_mem' := by
        rintro _ _ ⟨m, w, h, rfl⟩ ⟨m', w', h', rfl⟩
        refine ⟨m + m', w + w', ?_, ?_⟩
        · rw [ddMk_add, map_add, h, h', dwMk_add]
        · simp only [Submodule.coe_add]; abel
      zero_mem' := ⟨0, 0, by rw [ddMk_zero, map_zero, dwMk_zero], by simp⟩
      smul_mem' := by
        rintro c _ ⟨m, w, h, rfl⟩
        refine ⟨c • m, c • w, ?_, ?_⟩
        · rw [ddMk_smul, map_smul, h, dwMk_smul]
        · simp only [Submodule.coe_smul]; rw [smul_add] }
  have GI : ∀ (m : ↥(MMsharp H t)) (w : ↥(ThSharp H t N)),
      η (ddMk H t m) = dwMk H t N w ↔ (m : V) + w ∈ Λ := by
    intro m w
    constructor
    · intro h; exact ⟨m, w, h, rfl⟩
    · rintro ⟨m₀, w₀, h₀, e⟩
      obtain ⟨e1, e2⟩ := huniq m₀.2.1 m.2.1 w₀.2.1 w.2.1 e
      have : m₀ = m := Subtype.ext e1
      have : w₀ = w := Subtype.ext e2
      subst_vars
      exact h₀
  have hNΛ : N ≤ Λ := by
    intro n hn
    refine ⟨0, ⟨n, hNs n hn⟩, ?_, by simp⟩
    rw [ddMk_zero, map_zero, eq_comm, dwMk_eq_zero]
    exact hn
  have hgΛ : ∀ a, H.MMfam t a ∈ Λ := by
    intro a
    have ha : H.MMfam t a ∈ MMo H t := Submodule.subset_span ⟨a, rfl⟩
    refine ⟨⟨_, hMMs _ ha⟩, 0, ?_, by simp⟩
    rw [dwMk_zero, (ddMk_eq_zero H t _).2 ha, map_zero]
  have hMMΛ : MMo H t ≤ Λ := Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact hgΛ a)

  have hInf : Λ ⊓ (H.W0 t.f t.f').restrictScalars M.L.O = N := by
    apply le_antisymm
    · rintro x ⟨⟨m, w, h, rfl⟩, hx⟩
      have hxW : (m : V) + w ∈ H.W0 t.f t.f' := hx
      have hm0 : (m : V) = 0 := hdis _ m.2.1 (by
        have := Submodule.sub_mem _ hxW w.2.1
        rwa [add_sub_cancel_right] at this)
      have hm : m = 0 := Subtype.ext hm0
      subst hm
      rw [ddMk_zero, map_zero, eq_comm, dwMk_eq_zero] at h
      simpa using h
    · intro n hn
      exact ⟨hNΛ hn, hNW hn⟩

  have hPrim : H.Prim Λ (H.MMfam t) := by
    refine ⟨hgΛ, linIndep_of_gram H (H.MMfam t) hG, ?_⟩
    rintro x ⟨m, w, h, rfl⟩ hxU
    have hw0 : (w : V) = 0 := hdis _ (by
      have := Submodule.sub_mem _ hxU m.2.1
      rwa [add_sub_cancel_left] at this) w.2.1
    have hw : w = 0 := Subtype.ext hw0
    subst hw
    rw [dwMk_zero, ← map_zero η, η.injective.eq_iff, ddMk_eq_zero] at h
    simpa [MMo] using h

  have hfwd : ∀ x ∈ Λ, ∀ y ∈ Λ, H.h x y ∈ M.L.O := by
    rintro _ ⟨m, w, h, rfl⟩ _ ⟨m', w', h', rfl⟩
    have := hη m m' w w' h h'
    rw [h_expand, hermitian_span_orthogonal_W0 H t m.2.1 w'.2.1, hermitian_W0_orthogonal_span H t m'.2.1 w.2.1, add_zero, add_zero]
    exact this
  have hdual : ∀ x, x ∈ Λ ↔ ∀ y ∈ Λ, H.h x y ∈ M.L.O := by
    intro x
    refine ⟨hfwd x, fun hx => ?_⟩
    obtain ⟨m, hm, w, hw, rfl⟩ := hdec x
    have hms : m ∈ MMsharp H t := ⟨hm, fun m' hm' => by
      have := hx m' (hMMΛ hm')
      rwa [H.h_add_left, hermitian_W0_orthogonal_span H t (mem_spanE_of_mem_MMo H t hm') hw, add_zero] at this⟩
    have hws : w ∈ ThSharp H t N := ⟨hw, fun n hn => by
      have := hx n (hNΛ hn)
      rwa [H.h_add_left, hermitian_span_orthogonal_W0 H t hm (hNW hn), zero_add] at this⟩
    obtain ⟨w₀, hw₀⟩ := exists_rep H t N (η (ddMk H t ⟨m, hms⟩))
    have hin₀ : m + (w₀ : V) ∈ Λ := (GI ⟨m, hms⟩ w₀).1 hw₀.symm
    set v : ↥(ThSharp H t N) := ⟨w, hws⟩ - w₀ with hv
    have hvV : (v : V) = w - w₀ := rfl
    obtain ⟨mv, hmv⟩ := exists_rep' H t (η.symm (dwMk H t N v))
    have hmv' : η (ddMk H t mv) = dwMk H t N v := by rw [hmv, LinearEquiv.apply_symm_apply]
    have hint : ∀ u ∈ MMsharp H t, H.h mv u ∈ M.L.O := by
      intro u hu
      obtain ⟨w', hw'⟩ := exists_rep H t N (η (ddMk H t ⟨u, hu⟩))
      have h1 : H.h mv u + H.h v w' ∈ M.L.O := hη mv ⟨u, hu⟩ v w' hmv' hw'.symm
      have hin : u + (w' : V) ∈ Λ := (GI ⟨u, hu⟩ w').1 hw'.symm
      have h2 := hx _ hin
      rw [h_expand, hermitian_span_orthogonal_W0 H t hm w'.2.1, hermitian_W0_orthogonal_span H t hu.1 hw, add_zero, add_zero] at h2
      have h4 := hfwd _ hin₀ _ hin
      rw [h_expand, hermitian_span_orthogonal_W0 H t hm w'.2.1, hermitian_W0_orthogonal_span H t hu.1 w₀.2.1, add_zero, add_zero] at h4
      have h5 : H.h v w' ∈ M.L.O := by
        have e : H.h (v : V) w' = (H.h m u + H.h w w') - (H.h m u + H.h w₀ w') := by
          rw [hvV, h_sub_left]; ring
        rw [e]; exact M.L.O.sub_mem h2 h4
      have := M.L.O.sub_mem h1 h5
      rwa [add_sub_cancel_right] at this
    have hmvM : (mv : V) ∈ MMo H t := mem_MMo_of_dual H t hG mv.2.1 hint
    have hvN : (v : V) ∈ N := by
      rw [← dwMk_eq_zero, ← hmv', (ddMk_eq_zero H t mv).2 hmvM, map_zero]
    have e : m + w = (m + (w₀ : V)) + (v : V) := by rw [hvV]; abel
    rw [e]
    exact Λ.add_mem hin₀ (hNΛ hvN)

  have hspan : Submodule.span E (Λ : Set V) = ⊤ := by
    apply eq_top_iff.2
    rw [← hU.sup_eq_top, ← hW]
    apply sup_le
    · exact Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact Submodule.subset_span (hgΛ a))
    · rw [← hNspan]; exact Submodule.span_mono (fun x hx => hNΛ hx)

  have hdualfam : ∀ j, ∃ u ∈ U, ∀ i, H.h u (H.MMfam t i) = if i = j then 1 else 0 :=
    fun j => exists_dual H _ hG j
  choose u hu hu' using hdualfam
  have husharp : ∀ j, u j ∈ MMsharp H t := fun j => dual_mem_sharp H t (hu j) j (hu' j)
  have spanU_le : Submodule.span M.L.O (Set.range u) ≤ MMsharp H t :=
    Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact husharp j)
  choose wj hwj using fun j => exists_rep H t N (η (ddMk H t ⟨u j, husharp j⟩))
  set S := N ⊔ Submodule.span M.L.O (Set.range fun j => u j + (wj j : V)) with hS
  have key : ∀ y ∈ Submodule.span M.L.O (Set.range u), ∀ (hy : y ∈ MMsharp H t) (w : ↥(ThSharp H t N)),
      η (ddMk H t ⟨y, hy⟩) = dwMk H t N w → y + (w : V) ∈ S := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy' =>
      obtain ⟨j, rfl⟩ := hy'
      intro hy w hw
      have e0 : (⟨u j, hy⟩ : ↥(MMsharp H t)) = ⟨u j, husharp j⟩ := rfl
      rw [e0, ← hwj j, dwMk_eq_iff] at hw
      have e : u j + (w : V) = (u j + wj j) + ((w : V) - wj j) := by abel
      rw [e]
      refine S.add_mem (Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)) (Submodule.mem_sup_left ?_)
      have := N.neg_mem hw
      rwa [neg_sub] at this
    | zero =>
      intro hy w hw
      have e0 : (⟨0, hy⟩ : ↥(MMsharp H t)) = 0 := rfl
      rw [e0, ddMk_zero, map_zero, eq_comm, dwMk_eq_zero] at hw
      rw [zero_add]; exact Submodule.mem_sup_left hw
    | add a b ha hb iha ihb =>
      intro hy w hw
      have has : a ∈ MMsharp H t := spanU_le ha
      have hbs : b ∈ MMsharp H t := spanU_le hb
      obtain ⟨wa, hwa⟩ := exists_rep H t N (η (ddMk H t ⟨a, has⟩))
      obtain ⟨wb, hwb⟩ := exists_rep H t N (η (ddMk H t ⟨b, hbs⟩))
      have hA := iha has wa hwa.symm
      have hB := ihb hbs wb hwb.symm
      have e0 : (⟨a + b, hy⟩ : ↥(MMsharp H t)) = ⟨a, has⟩ + ⟨b, hbs⟩ := rfl
      rw [e0, ddMk_add, map_add, ← hwa, ← hwb, ← dwMk_add, dwMk_eq_iff] at hw
      have e : a + b + (w : V) = (a + wa) + (b + wb) + ((w : V) - ↑(wa + wb)) := by
        simp only [Submodule.coe_add]; abel
      rw [e]
      refine S.add_mem (S.add_mem hA hB) (Submodule.mem_sup_left ?_)
      have := N.neg_mem hw
      rwa [neg_sub] at this
    | smul c a ha iha =>
      intro hy w hw
      have has : a ∈ MMsharp H t := spanU_le ha
      obtain ⟨wa, hwa⟩ := exists_rep H t N (η (ddMk H t ⟨a, has⟩))
      have hA := iha has wa hwa.symm
      have e0 : (⟨c • a, hy⟩ : ↥(MMsharp H t)) = c • ⟨a, has⟩ := rfl
      rw [e0, ddMk_smul, map_smul, ← hwa, ← dwMk_smul, dwMk_eq_iff] at hw
      have e : c • a + (w : V) = c • (a + wa) + ((w : V) - ↑(c • wa)) := by
        simp only [Submodule.coe_smul, smul_add]; abel
      rw [e]
      refine S.add_mem (S.smul_mem c hA) (Submodule.mem_sup_left ?_)
      have := N.neg_mem hw
      rwa [neg_sub] at this
  have hΛS : Λ = S := by
    apply le_antisymm
    · rintro x ⟨m, w, h, rfl⟩
      exact key m (sharp_le_span_dual H t hG u hu hu' m.2) m.2 w h
    · apply sup_le hNΛ
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact (GI ⟨u j, husharp j⟩ (wj j)).1 (hwj j).symm
  have hFG : Λ.FG := by
    rw [hΛS]; exact hNfg.sup (Submodule.fg_span (Set.finite_range _))
  refine ⟨Λ, ⟨⟨hFG, hspan, hdual⟩, hPrim, hInf, GI⟩, ?_⟩
  rintro Λ' ⟨hSD', hPrim', hInf', GI'⟩
  ext x
  constructor
  · intro hx
    obtain ⟨m, hm, w, hw, rfl⟩ := hdec x
    have hmΛ' : MMo H t ≤ Λ' := Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; exact hPrim'.1 a)
    have hNΛ' : N ≤ Λ' := by rw [← hInf']; exact inf_le_left
    have hms : m ∈ MMsharp H t := ⟨hm, fun m' hm' => by
      have := (hSD'.2.2 _).1 hx m' (hmΛ' hm')
      rwa [H.h_add_left, hermitian_W0_orthogonal_span H t (mem_spanE_of_mem_MMo H t hm') hw, add_zero] at this⟩
    have hws : w ∈ ThSharp H t N := ⟨hw, fun n hn => by
      have := (hSD'.2.2 _).1 hx n (hNΛ' hn)
      rwa [H.h_add_left, hermitian_span_orthogonal_W0 H t hm (hNW hn), zero_add] at this⟩
    exact (GI ⟨m, hms⟩ ⟨w, hws⟩).1 ((GI' ⟨m, hms⟩ ⟨w, hws⟩).2 hx)
  · rintro ⟨m, w, h, rfl⟩
    exact (GI' m w).1 h
end PI.LocCntLat.GC
