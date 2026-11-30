-- Prove2me | solution 1 for GlobalTheory.AdelicU.IsRestrGroup.exists_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:19:01.649217+00:00
-- url     : https://prove2.me/submissions/55ebec1b-e0af-42c1-bbbf-891132dd48d8

import Mathlib
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_5c.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUniqueIsProdMeasureFinAway
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal ENNReal Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {G ι κ : Type} {H : ι → Type} {P : κ → Type} [Group G] [∀ i, Group (H i)] [∀ k, Group (P k)]
  (p : ∀ i, G →* H i) (q : ∀ k, G →* P k) (K : ∀ k, Subgroup (P k))
variable [TopologicalSpace G] [∀ i, TopologicalSpace (H i)] [∀ k, TopologicalSpace (P k)]
variable [Fintype ι] [MeasurableSpace G] [∀ i, MeasurableSpace (H i)] [∀ k, MeasurableSpace (P k)]
variable {p q K} {μi : ∀ i, Measure (H i)} {μf : ∀ k, Measure (P k)} {μ : Measure G}
variable [IsTopologicalGroup G] [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [∀ i, IsTopologicalGroup (H i)] [∀ i, BorelSpace (H i)] [∀ i, LocallyCompactSpace (H i)]
  [∀ i, SecondCountableTopology (H i)] [∀ i, T2Space (H i)]
  [∀ k, IsTopologicalGroup (P k)] [∀ k, BorelSpace (P k)] [∀ k, LocallyCompactSpace (P k)]
  [∀ k, SecondCountableTopology (P k)] [∀ k, T2Space (P k)]
omit [LocallyCompactSpace G] [SecondCountableTopology G]
namespace GlobalTheory.AdelicU
namespace IsRestrGroup
theorem _root_.solution (D : IsRestrGroup p q K) (μi : ∀ i, Measure (H i)) (μf : ∀ k, Measure (P k))
    [∀ i, (μi i).IsHaarMeasure] [∀ k, (μf k).IsHaarMeasure] (ν : Measure G) [ν.IsHaarMeasure] (S : Finset κ) :
    ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ A B, (∀ i, MeasurableSet (A i)) → (∀ k ∈ S, MeasurableSet (B k)) →
      ν (cyl p q K S A B) = c * ((∏ i, μi i (A i)) * ∏ k ∈ S, μf k (B k)) := by
  classical
  let U : Subgroup G := ⨅ k, ⨅ (_ : k ∉ S), (K k).comap (q k)
  have hU : ∀ g, g ∈ U ↔ ∀ k ∉ S, q k g ∈ K k := fun g => by simp [U, Subgroup.mem_iInf]
  have hUo : IsOpen (U : Set G) :=
    Subgroup.isOpen_mono (H₁ := ⨅ k, (K k).comap (q k)) (fun g hg => (hU g).2 fun k _ => Subgroup.mem_iInf.1 hg k)
      (by convert D.isOpen_all using 1; ext g; simp [Subgroup.mem_iInf])
  have hemb : Topology.IsOpenEmbedding U.subtype := hUo.isOpenEmbedding_subtypeVal
  let π : U →* (∀ i, H i) × (∀ k : S, P k) :=
    ((Pi.monoidHom p).prod (Pi.monoidHom fun k : S => q k)).comp U.subtype
  have hπ : Continuous π :=
    ((continuous_pi D.cont_p).prodMk (continuous_pi fun k : S => D.cont_q k)).comp continuous_subtype_val
  have hs : Function.Surjective π := fun x => by
    obtain ⟨g, h1, h2, h3⟩ := D.exists_comp S x.1 x.2
    exact ⟨⟨g, (hU g).2 h3⟩, Prod.ext (funext h1) (funext h2)⟩
  haveI : (ν.comap U.subtype).IsHaarMeasure := Measure.IsHaarMeasure.comap (mH := inferInstance) ν hemb
  let m := (ν.comap U.subtype).map π
  have hm : ∀ A B, (∀ i, MeasurableSet (A i)) → (∀ k ∈ S, MeasurableSet (B k)) →
      m (Set.univ.pi A ×ˢ Set.univ.pi fun k : S => B k) = ν (cyl p q K S A B) := fun A B hA hB => by
    rw [Measure.map_apply hπ.measurable ((MeasurableSet.univ_pi hA).prod (MeasurableSet.univ_pi fun k : S => hB k k.2)),
      hemb.measurableEmbedding.comap_apply]
    congr 1
    ext g
    constructor
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
      exact ⟨fun i => h1 i trivial, fun k hk => h2 ⟨k, hk⟩ trivial, (hU u).1 u.2⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨g, (hU g).2 h3⟩, ⟨fun i _ => h1 i, fun k _ => h2 k k.2⟩, rfl⟩
  haveI : m.IsMulLeftInvariant := isMulLeftInvariant_map π.toMulHom hπ.measurable hs
  haveI : IsFiniteMeasureOnCompacts m := ⟨fun C hC => by
    let A : ∀ i, Set (H i) := fun i => (fun x => x.1 i) '' C
    let B : ∀ k, Set (P k) := fun k => if h : k ∈ S then (fun x => x.2 ⟨k, h⟩) '' C else ∅
    have hA : ∀ i, IsCompact (A i) := fun i => hC.image ((continuous_apply i).comp continuous_fst)
    have hB : ∀ k ∈ S, IsCompact (B k) := fun k hk => by
      simp only [B, dif_pos hk]
      exact hC.image ((continuous_apply _).comp continuous_snd)
    refine (measure_mono (t := Set.univ.pi A ×ˢ Set.univ.pi fun k : S => B k) fun x hx =>
      ⟨fun i _ => ⟨x, hx, rfl⟩, fun k _ => ?_⟩).trans_lt ?_
    · simp only [B, dif_pos k.2]
      exact ⟨x, hx, rfl⟩
    · rw [hm A B (fun i => (hA i).measurableSet) fun k hk => (hB k hk).measurableSet]
      exact (D.isCompact_cyl S A B hA hB).measure_lt_top⟩
  have e := Measure.isMulLeftInvariant_eq_smul m ((Measure.pi μi).prod (Measure.pi fun k : S => μf k))
  refine ⟨_, fun h0 => ?_, fun A B hA hB => by
    rw [← hm A B hA hB, e, Measure.smul_apply, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi,
      Finset.prod_coe_sort S fun k => μf k (B k)]; rfl⟩
  rw [h0, zero_smul] at e
  have h1 := hm (fun _ => Set.univ) (fun _ => Set.univ) (fun _ => .univ) fun _ _ => .univ
  rw [e] at h1
  exact (hUo.measure_pos ν ⟨1, U.one_mem⟩).ne'
    (measure_mono_null (t := cyl p q K S (fun _ => Set.univ) fun _ => Set.univ)
      (fun g hg => ⟨fun _ => trivial, fun _ _ => trivial, (hU g).1 hg⟩) h1.symm)
end IsRestrGroup
end GlobalTheory.AdelicU
