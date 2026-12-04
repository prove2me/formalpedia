-- Prove2me | solution 1 for GlobalTheory.FlagBase.Test.isAdapted_rank_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:28:08.876167+00:00
-- url     : https://prove2.me/submissions/88244373-7f30-4d61-ab0e-aa722a1c01df

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_7b.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaussDensDefinite
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
import Definitions.hex_32.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlVolEqTsumSlabVol
import Theorems.hex_fb.hex_d9.Thm_GlobalTheory_FlagBase_Test_dual_intLat_one
import Theorems.hex_bf.hex_fb.Thm_GlobalTheory_FlagBase_Test_colM_gram
import Theorems.hex_80.hex_fe.Thm_GlobalTheory_FlagBase_Test_colM_mulVec
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3b.hex_3f.Thm_GlobalTheory_GaussMean_Test_lamX_one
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
open MeasureTheory NumberField Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.FlagBase GlobalTheory.FlagBase.Test
open Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.AutInhab
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
namespace GlobalTheory.FlagBase.Test
theorem _root_.solution (cm : Formalism.BasicNotions.CMData F E) :
    IsAdapted (ofSigns cm ![true, false, true]) (ofSigns cm ![true]) (RingEquiv.refl E) 1 (a := 1) (fun _ => 1)
      (lineFlag E) (fun _ => intLat E 1) 1 (fun _ => colM (E := E) ![1, 1, 0]) (fun _ => colM (E := E) ![0, -1, 1])
      (colM (E := E) ![1, 1, -1]) := by
  unfold IsAdapted
  rw [GlobalTheory.GaussMean.Test.lamX_one, GlobalTheory.GaussMean.Test.lamX_one]
  refine ⟨fun _ => rfl, rfl, fun _ => (⟨intLat_fg 1, intLat_span 1⟩ : Submodule.IsLattice E (intLat E 1)), fun i k => ⟨?_, ?_, fun h => absurd (Subsingleton.elim _ _) h⟩,
    fun _ => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · have h : (colM (E := E) ![1, 1, 0])ᴴ * signMat E ![true, false, true] * colM (E := E) ![1, 1, 0] = 0 := by
      rw [colM_gram]; ext a b; obtain rfl := Subsingleton.elim a b; simp [signMat]
    exact h
  · have h : (colM (E := E) ![0, -1, 1])ᴴ * signMat E ![true, false, true] * colM (E := E) ![0, -1, 1] = 0 := by
      rw [colM_gram]; ext a b; obtain rfl := Subsingleton.elim a b; simp [signMat]
    exact h
  · have h : (colM (E := E) ![1, 1, 0])ᴴ * signMat E ![true, false, true] * colM (E := E) ![0, -1, 1] = 1 := by
      rw [colM_gram]; ext a b; obtain rfl := Subsingleton.elim a b; simp [signMat]
    exact h
  · have h : (colM (E := E) ![1, 1, 0])ᴴ * signMat E ![true, false, true] * colM (E := E) ![1, 1, -1] = 0 := by
      rw [colM_gram]; ext a b; obtain rfl := Subsingleton.elim a b; simp [signMat]
    exact h
  · have h : (colM (E := E) ![0, -1, 1])ᴴ * signMat E ![true, false, true] * colM (E := E) ![1, 1, -1] = 0 := by
      rw [colM_gram]; ext a b; obtain rfl := Subsingleton.elim a b; simp [signMat]
    exact h
  · have h : (colM (E := E) ![1, 1, -1])ᴴ * signMat E ![true, false, true] * colM (E := E) ![1, 1, -1] = (signMat E ![true]).map (RingEquiv.refl E) := by
      rw [colM_gram]; ext a b; obtain rfl := Subsingleton.elim a b; simp [signMat]
    exact h
  · show ∀ z : Fin 3 → E, z ∈ intLat E 3 ↔ ∃ (u u' : Fin 1 → Fin 1 → E) (y : Fin 1 → E), (∀ i, u i ∈ intLat E 1) ∧
      (∀ i, ∀ t ∈ intLat E 1, star t ⬝ᵥ u' i ∈ (algebraMap (𝓞 E) E).range) ∧ y ∈ intLat E 1 ∧
      z = ∑ i, colM (E := E) ![1, 1, 0] *ᵥ u i + ∑ i, colM (E := E) ![0, -1, 1] *ᵥ u' i + colM (E := E) ![1, 1, -1] *ᵥ y
    intro z
    simp only [dual_intLat_one]
    simp only [mem_intLat, colM_mulVec, Fin.sum_univ_one]
    constructor
    · intro h
      refine ⟨fun _ _ => z 1 + z 2, fun _ _ => z 0 - z 1, fun _ => z 0 - z 1 - z 2, fun _ _ => add_mem (h 1) (h 2),
        fun _ => sub_mem (h 0) (h 1), fun _ => sub_mem (sub_mem (h 0) (h 1)) (h 2), ?_⟩
      funext a; fin_cases a <;> simp <;> ring
    · rintro ⟨u, u', y, hu, hu', hy, rfl⟩ a
      fin_cases a
      · simpa using add_mem (hu 0 0) (hy 0)
      · simpa using add_mem (add_mem (hu 0 0) (neg_mem (hu' 0))) (hy 0)
      · simpa using add_mem (hu' 0) (neg_mem (hy 0))
  · show ∀ (k : Fin 2) (z : Fin 3 → E), z ∈ lineFlag E k ↔ ∃ u : Fin 1 → Fin 1 → E, (∀ i, u i ∈ intLat E 1) ∧
      (∀ i : Fin 1, ¬ i.castSucc < k → u i = 0) ∧ z = ∑ i, colM (E := E) ![1, 1, 0] *ᵥ u i
    intro k z
    fin_cases k
    · simp only [lineFlag, Fin.sum_univ_one]
      constructor
      · intro h
        exact ⟨0, fun _ => zero_mem _, fun _ _ => rfl, by simpa using h⟩
      · rintro ⟨u, -, h, rfl⟩
        simp [h 0 (by simp)]
    · simp only [lineFlag, Fin.sum_univ_one]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨fun _ => u, fun _ => hu, fun i hi => absurd (by fin_cases i; simp) hi, rfl⟩
      · rintro ⟨u, hu, -, rfl⟩
        exact ⟨u 0, hu 0, rfl⟩
end GlobalTheory.FlagBase.Test
