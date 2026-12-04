-- Prove2me | solution 1 for GlobalTheory.IdNF.idNF_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:19:20.124459+00:00
-- url     : https://prove2.me/submissions/a97f1b22-03b8-44d7-a49b-bf791d667482

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_65.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryHostFieldArithmeticConditionsProofStatement
import Definitions.hex_51.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedFrameSelfNormalFormExistsProof
import Theorems.hex_01.hex_29.Thm_GlobalTheory_IdNF_right_zero
import Theorems.hex_88.hex_0e.Thm_GlobalTheory_IdNF_aaF_inv
import Theorems.hex_06.hex_a9.Thm_GlobalTheory_IdNF_Xa_r
import Theorems.hex_8f.hex_b1.Thm_GlobalTheory_IdNF_line_le
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_9e.hex_71.Thm_Formalism_MainNotions_LatticeGluingRadicals_p_mem_orth
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_35.hex_1e.Thm_GlobalTheory_HermLat_isUnimod_iff
import Theorems.hex_d6.hex_a1.Thm_GlobalTheory_HermLat_mem_perp_iff
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.locC_Fp
attribute [local simp] Formalism.L2.S.ptEquiv_apply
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
open NumberField Formalism.BasicNotions
open GlobalTheory GlobalTheory.IdNF
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {n : ℕ}
namespace GlobalTheory.IdNF
theorem _root_.solution (F : Formalism.MainNotions.S.FlagG S r (n : E)) (hT : ((n : ℕ) : E) ≠ 0) (𝔡 : Ideal (𝓞 E)) (h𝔡 : 𝔡 ≠ ⊥)
    (h𝔡s : ∀ x ∈ 𝔡, ∃ y ∈ 𝔡, (y : E) = star (x : E))
    (hP : Formalism.MainNotions.LatticeGluingRadicals.PosX (⟨F, F.z⟩ : Formalism.MainNotions.S.Lat.LFlag S r (n : E)))
    (f : Fin r → S.V) (hff : ∀ a b, S.hT (f a) (f b) = 0)
    (hfe : ∀ a b, S.hT (f a) (F.e b) = if a = b then 1 else 0)
    (Λ L : Submodule (𝓞 E) S.V) (hLe : ∀ x ∈ L, ∀ a, S.hT (F.e a) x = 0)
    (hLf : ∀ x ∈ L, ∀ a, S.hT (f a) x = 0) (hz : F.z ∈ L)
    (hΛ : Λ = Formalism.L2.SG.Saturated.latSpan (aaF 𝔡) F.e ⊔ L ⊔
      Formalism.L2.SG.Saturated.latSpan (fun a => (aaF 𝔡 a)⁻¹) f)
    (hlat : Submodule.IsLattice E Λ) (huni : Formalism.HermitianLatticesTheory.IsUnimodular S.hT Λ)
    (hprim : ∀ c : E, c • F.z ∈ Formalism.MainNotions.S.Lat.Lsub Λ (⟨F, F.z⟩ : Formalism.MainNotions.S.Lat.LFlag S r (n : E)) →
      ∃ o : 𝓞 E, (o : E) = c) (g : ℕ) :
    (idNF F hT 𝔡 h𝔡 h𝔡s hP f hff hfe (fun a => hLf _ hz a)).IsTerm g Λ ∧
      (idNF F hT 𝔡 h𝔡 h𝔡s hP f hff hfe (fun a => hLf _ hz a)).Ref
        (GlobalTheory.HermLat.latL (GlobalTheory.TypeAsm.frF F hT) (GlobalTheory.TypeAsm.frF F hT) Λ) = Λ := by
  set N := idNF F hT 𝔡 h𝔡 h𝔡s hP f hff hfe (fun a => hLf _ hz a) with hN

  have hval : ∀ c, ∀ y ∈ Λ, S.hT (f c) y ∈ (aaF 𝔡 c : Submodule (𝓞 E) E) := by
    intro c
    have hle : Λ ≤ (aaF 𝔡 c : Submodule (𝓞 E) E).comap ((S.hT (f c)).restrictScalars (𝓞 E)) := by
      rw [hΛ]
      refine sup_le (sup_le ?_ ?_) ?_
      · refine Submodule.span_le.2 ?_
        rintro _ ⟨a, x, hx, rfl⟩
        show S.hT (f c) (x • F.e a) ∈ (aaF 𝔡 c : Submodule (𝓞 E) E)
        rw [map_smul, hfe, smul_eq_mul]
        by_cases h : c = a
        · subst h; simpa using hx
        · rw [if_neg h, mul_zero]; exact Submodule.zero_mem _
      · intro x hx
        show S.hT (f c) x ∈ (aaF 𝔡 c : Submodule (𝓞 E) E)
        rw [hLf x hx c]; exact Submodule.zero_mem _
      · refine Submodule.span_le.2 ?_
        rintro _ ⟨a, x, hx, rfl⟩
        show S.hT (f c) (x • f a) ∈ (aaF 𝔡 c : Submodule (𝓞 E) E)
        rw [map_smul, hff, smul_zero]; exact Submodule.zero_mem _
    intro y hy; exact hle hy
  have hXa0 : ∀ a : Fin r, ∀ x ∈ F.Xa a.val, S.hT (f a) x = 0 := by
    intro a
    refine right_zero ?_
    rintro _ ⟨i, hi, rfl⟩
    rw [hfe, if_neg]
    rintro rfl; exact lt_irrefl _ (show a.val < a.val from hi)
  have hXcoord : ∀ x ∈ F.X, x = ∑ c, S.hT (f c) x • F.e c := by
    intro x hx
    obtain ⟨s, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hx
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    simp [map_sum, hfe]
  have hXiso : ∀ x ∈ F.X, ∀ y ∈ F.X, S.hT x y = 0 := by
    intro x hx y hy
    refine left_zero ?_ x hx
    rintro _ ⟨a, rfl⟩
    exact right_zero (by rintro _ ⟨b, rfl⟩; exact F.e_iso a b) y hy
  have hframe : GlobalTheory.HermLat.IsFrame (GlobalTheory.TypeAsm.frF F hT) Λ N.aa := by
    refine ⟨fun a => ?_, ?_⟩
    · ext t
      show t • F.fvec a.castSucc ∈ Λ ⊔ GlobalTheory.HermLat.rs (𝓞 E) ((GlobalTheory.TypeAsm.frF F hT).Xa a.castSucc.val) ↔
        t ∈ (aaF 𝔡 a : Submodule (𝓞 E) E)
      rw [GlobalTheory.TypeAsm.fv_cast, frXa]
      constructor
      · intro ht
        obtain ⟨y, hy, x, hx, hxy⟩ := Submodule.mem_sup.1 ht
        have h1 : S.hT (f a) (t • F.e a) = t := by rw [map_smul, hfe, if_pos rfl, smul_eq_mul, mul_one]
        rw [← hxy, map_add, hXa0 a x hx, add_zero] at h1
        rw [← h1]; exact hval a y hy
      · intro ht
        apply Submodule.mem_sup_left
        rw [hΛ]
        exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span ⟨a, t, ht, rfl⟩))
    · ext t
      show t • F.fvec (Fin.last r) ∈ Λ ⊔ GlobalTheory.HermLat.rs (𝓞 E) ((GlobalTheory.TypeAsm.frF F hT).Xa (Fin.last r).val) ↔
        t ∈ (1 : Submodule (𝓞 E) E)
      rw [GlobalTheory.TypeAsm.fv_last, frXa, Submodule.mem_one]
      constructor
      · intro ht
        obtain ⟨y, hy, x, hx, hxy⟩ := Submodule.mem_sup.1 ht
        have hxX : x ∈ F.X := by rw [← Xa_r]; exact hx
        have hzo : ∀ w ∈ F.X, S.hT w (t • F.z) = 0 := by
          refine left_zero ?_
          rintro _ ⟨a, rfl⟩
          rw [map_smul, F.z_orth a, smul_zero]
        have hyo : ∀ w ∈ F.X, S.hT w y = 0 := by
          intro w hw
          have hy' : y = t • F.z - x := by rw [← hxy]; abel
          rw [hy', map_sub, hzo w hw, hXiso w hw x hxX, sub_zero]
        obtain ⟨o, ho⟩ := hprim t (by
          refine Submodule.mem_inf.2 ⟨?_, ?_⟩
          · refine Submodule.mem_sup.2 ⟨y, Submodule.mem_inf.2 ⟨hy, ?_⟩, x, hxX, hxy⟩
            exact Formalism.MainNotions.LatticeGluingRadicals.p_mem_orth.2 hyo
          · exact Formalism.MainNotions.LatticeGluingRadicals.p_mem_orth.2 hzo)
        exact ⟨o, ho⟩
      · rintro ⟨o, rfl⟩
        apply Submodule.mem_sup_left
        rw [algebraMap_smul, hΛ]
        exact Submodule.mem_sup_left (Submodule.mem_sup_right (L.smul_mem o hz))
  refine ⟨⟨⟨?_, hframe, hframe⟩, fun a t x' hx' h => ⟨x', hx', h, by rw [sub_self]; exact Submodule.zero_mem _⟩⟩, ?_⟩
  · refine (GlobalTheory.HermLat.isUnimod_iff _ _).2 ⟨hlat, ?_⟩
    rw [show (GlobalTheory.TypeAsm.spH S).B.flip = S.hT from LinearMap.flip_flip S.hT]
    exact huni

  have hperpL : ∀ l ∈ L, ∀ w ∈ (GlobalTheory.TypeAsm.frF F hT).X ⊔ (GlobalTheory.TypeAsm.frF F hT).X ⊔ N.Ist, S.hT w l = 0 := by
    intro l hl w hw
    have hle : (GlobalTheory.TypeAsm.frF F hT).X ⊔ (GlobalTheory.TypeAsm.frF F hT).X ⊔ N.Ist ≤ LinearMap.ker (S.hT.flip l) := by
      have h1 : (GlobalTheory.TypeAsm.frF F hT).X ≤ LinearMap.ker (S.hT.flip l) := by
        rw [frX]
        refine Submodule.span_le.2 ?_
        rintro _ ⟨a, rfl⟩
        simp [hLe l hl a]
      refine sup_le (sup_le h1 h1) (Submodule.span_le.2 ?_)
      rintro _ ⟨b, -, rfl⟩
      show S.hT.flip l (f b) = 0
      simp [hLf l hl b]
    simpa using hle hw
  have hP0 : N.P0 ≤ Λ := by
    unfold GlobalTheory.DegCnt.NF.P0
    refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
    · refine iSup_le fun a => line_le fun x hx => ?_
      show x • F.fvec a.castSucc ∈ Λ
      rw [GlobalTheory.TypeAsm.fv_cast, hΛ]
      exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span ⟨a, x, hx, rfl⟩))
    · refine iSup_le fun a => iSup_le fun h => ?_
      exact absurd (show a.val < 0 from h) (Nat.not_lt_zero _)
    · refine line_le fun x hx => ?_
      obtain ⟨o, rfl⟩ := Submodule.mem_one.1 hx
      show algebraMap (𝓞 E) E o • F.fvec (Fin.last r) ∈ Λ
      rw [GlobalTheory.TypeAsm.fv_last, algebraMap_smul, hΛ]
      exact Submodule.mem_sup_left (Submodule.mem_sup_right (L.smul_mem o hz))
    · refine iSup_le fun a => iSup_le fun _ => line_le fun x hx => ?_
      show x • f a ∈ Λ
      rw [hΛ]
      refine Submodule.mem_sup_right (Submodule.subset_span ⟨a, x, ?_, rfl⟩)
      show x ∈ (aaF 𝔡 a)⁻¹
      rw [aaF_inv]; exact hx
  have hLL : GlobalTheory.HermLat.latL (GlobalTheory.TypeAsm.frF F hT) (GlobalTheory.TypeAsm.frF F hT) Λ ⊓
      GlobalTheory.HermLat.rs (𝓞 E) N.Wn ≤ Λ := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := Submodule.mem_inf.1 hv
    obtain ⟨-, hv3⟩ := Submodule.mem_inf.1 hv1
    obtain ⟨y, hy, x, hx, rfl⟩ := Submodule.mem_sup.1 hv3
    have hfc : ∀ c, S.hT (f c) (y + x) = 0 := fun c =>
      (GlobalTheory.HermLat.mem_perp_iff _ _ _).1 hv2 (f c)
        (Submodule.mem_sup_right (Submodule.subset_span ⟨c, Nat.zero_le _, rfl⟩))
    have hxX : x ∈ F.X := by rw [← frX F hT]; exact hx
    have hx' : x ∈ Λ := by
      rw [hXcoord x hxX]
      refine Submodule.sum_mem _ fun c _ => ?_
      have hc : S.hT (f c) x = -S.hT (f c) y := by
        have := hfc c
        rw [map_add] at this
        exact eq_neg_of_add_eq_zero_right this
      rw [hΛ]
      refine Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.subset_span ⟨c, _, ?_, rfl⟩))
      rw [hc]; exact Submodule.neg_mem _ (hval c y hy)
    exact Submodule.add_mem _ hy hx'
  refine le_antisymm (sup_le hP0 hLL) ?_
  have key : Formalism.L2.SG.Saturated.latSpan (aaF 𝔡) F.e ⊔ L ⊔
      Formalism.L2.SG.Saturated.latSpan (fun a => (aaF 𝔡 a)⁻¹) f ≤
      N.Ref (GlobalTheory.HermLat.latL (GlobalTheory.TypeAsm.frF F hT) (GlobalTheory.TypeAsm.frF F hT) Λ) := by
    refine sup_le (sup_le ?_ ?_) ?_
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨a, x, hx, rfl⟩
      refine Submodule.mem_sup_left ?_
      unfold GlobalTheory.DegCnt.NF.P0
      refine Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left ?_))
      refine Submodule.mem_iSup_of_mem a ⟨x, hx, ?_⟩
      show x • F.fvec a.castSucc = x • F.e a
      rw [GlobalTheory.TypeAsm.fv_cast]
    · intro l hl
      refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩)
      · refine (GlobalTheory.HermLat.mem_perp_iff _ _ _).2 fun w hw => ?_
        exact hperpL l hl w (Submodule.mem_sup_left hw)
      · refine Submodule.mem_sup_left ?_
        rw [hΛ]; exact Submodule.mem_sup_left (Submodule.mem_sup_right hl)
      · exact (GlobalTheory.HermLat.mem_perp_iff _ _ _).2 fun w hw => hperpL l hl w hw
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨a, x, hx, rfl⟩
      refine Submodule.mem_sup_left ?_
      unfold GlobalTheory.DegCnt.NF.P0
      refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem (Nat.zero_le _) ?_))
      refine ⟨x, ?_, rfl⟩
      change x ∈ (aaF 𝔡 a)⁻¹ at hx
      rw [aaF_inv] at hx; exact hx
  rwa [← hΛ] at key
end GlobalTheory.IdNF
