-- Prove2me | solution 1 for Formalism.L2.Col.rlc_mem_hat_baseLb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:35:05.630615+00:00
-- url     : https://prove2.me/submissions/507d59f9-85b9-4910-8459-cbca6e0486f5

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Theorems.hex_90.hex_ac.Thm_Formalism_L2_Col_rlc_mem_baseLb
import Theorems.hex_46.hex_fc.Thm_Formalism_L2_Col_rlc_mem_I
import Theorems.hex_94.hex_18.Thm_Formalism_L2_Col_rlc_mem_idS_I
import Theorems.hex_c0.hex_9a.Thm_Formalism_L2_Col_rlc_single_mem
import Theorems.hex_09.hex_b9.Thm_Formalism_L2_Col_rlc_single_smul
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b9.hex_75.Thm_Formalism_L2_DIV_resS_oToS
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E))
namespace Formalism.L2.Col
theorem _root_.solution (z : Fin n → E ⊗[F] Formalism.L2.Herm.Af F) :
    z ∈ Formalism.UG.latS (F := F) (Formalism.L2.Herm.Af F) (Formalism.L2.Herm.intAf F E) (baseLb E n ST) ↔
      ∃ h : ∀ i, z i ∈ Formalism.L2.Herm.intAf F E, ∀ P ∈ ST, Formalism.L2.DIV.resS F P ⟨z (lastIdx n), h _⟩ = 0 := by
  classical
  constructor
  · intro hz
    refine Submodule.span_induction (p := fun z _ => ∃ h : ∀ i, z i ∈ Formalism.L2.Herm.intAf F E,
      ∀ P ∈ ST, Formalism.L2.DIV.resS F P ⟨z (lastIdx n), h _⟩ = 0) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨r, hr, h0⟩ := (rlc_mem_baseLb n ST x).1 hx
      refine ⟨fun i => by show iA F E (x i) ∈ _; rw [← hr]; exact iA_mem _, fun P hP => ?_⟩
      have e : (⟨iA F E (x (lastIdx n)), by rw [← hr]; exact iA_mem _⟩ : Formalism.L2.Herm.intAf F E) =
          Formalism.L2.DIV.oToS F E (r (lastIdx n)) :=
        Subtype.ext (show iA F E (x (lastIdx n)) = iA F E (algebraMap (𝓞 E) E (r (lastIdx n))) by rw [hr])
      show Formalism.L2.DIV.resS F P ⟨iA F E (x (lastIdx n)), _⟩ = 0
      rw [e, Formalism.L2.DIV.resS_oToS]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (h0 P hP)
    · exact ⟨fun _ => Subring.zero_mem _, fun P _ => map_zero (Formalism.L2.DIV.resS F P)⟩
    · rintro a b _ _ ⟨ha, ha0⟩ ⟨hb, hb0⟩
      refine ⟨fun i => Subring.add_mem _ (ha i) (hb i), fun P hP => ?_⟩
      have e : (⟨(a + b) (lastIdx n), Subring.add_mem _ (ha _) (hb _)⟩ : Formalism.L2.Herm.intAf F E) =
          ⟨a (lastIdx n), ha _⟩ + ⟨b (lastIdx n), hb _⟩ := rfl
      rw [e, map_add, ha0 P hP, hb0 P hP, add_zero]
    · rintro c a _ ⟨ha, ha0⟩
      refine ⟨fun i => Subring.mul_mem _ c.2 (ha i), fun P hP => ?_⟩
      have e : (⟨(c • a) (lastIdx n), Subring.mul_mem _ c.2 (ha _)⟩ : Formalism.L2.Herm.intAf F E) =
          c * ⟨a (lastIdx n), ha _⟩ := rfl
      rw [e, map_mul, ha0 P hP, mul_zero]
  · rintro ⟨h, h0⟩
    have hsum : z = ∑ i, Pi.single i (z i) := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; exact Pi.single_eq_of_ne hij.symm _
      · intro hj; exact absurd (Finset.mem_univ _) hj
    rw [hsum]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : i = lastIdx n
    · subst hi
      have ht := rlc_mem_idS_I ST h0
      have hmap : Formalism.L2.DIV.idS F (rlc_I ST) = Ideal.span (Formalism.L2.DIV.oToS F E '' (rlc_I ST : Set (𝓞 E))) := rfl
      rw [hmap] at ht
      suffices key : ∀ t ∈ Ideal.span (Formalism.L2.DIV.oToS F E '' (rlc_I ST : Set (𝓞 E))),
          (Pi.single (lastIdx n) (t : E ⊗[F] Formalism.L2.Herm.Af F) : Fin n → E ⊗[F] Formalism.L2.Herm.Af F) ∈
            Formalism.UG.latS (F := F) (Formalism.L2.Herm.Af F) (Formalism.L2.Herm.intAf F E) (baseLb E n ST) from key _ ht
      intro t ht'
      refine Submodule.span_induction (p := fun (t : Formalism.L2.Herm.intAf F E) _ => (Pi.single (lastIdx n) (t : E ⊗[F] Formalism.L2.Herm.Af F) :
        Fin n → E ⊗[F] Formalism.L2.Herm.Af F) ∈
        Formalism.UG.latS (F := F) (Formalism.L2.Herm.Af F) (Formalism.L2.Herm.intAf F E) (baseLb E n ST)) ?_ ?_ ?_ ?_ ht'
      · rintro _ ⟨a, ha, rfl⟩
        exact rlc_single_mem n ST _ a fun _ => (rlc_mem_I ST a).1 ha
      · show (Pi.single (lastIdx n) (0 : E ⊗[F] Formalism.L2.Herm.Af F) : Fin n → E ⊗[F] Formalism.L2.Herm.Af F) ∈ _
        rw [Pi.single_zero]; exact Submodule.zero_mem _
      · intro a b _ _ ha hb
        show (Pi.single (lastIdx n) ((a : E ⊗[F] Formalism.L2.Herm.Af F) + b) : Fin n → E ⊗[F] Formalism.L2.Herm.Af F) ∈ _
        rw [Pi.single_add]; exact Submodule.add_mem _ ha hb
      · intro c a _ ha
        show (Pi.single (lastIdx n) ((c : E ⊗[F] Formalism.L2.Herm.Af F) * a) : Fin n → E ⊗[F] Formalism.L2.Herm.Af F) ∈ _
        rw [rlc_single_smul]; exact Submodule.smul_mem _ c ha
    · have h1 := rlc_single_mem (F := F) n ST i 1 fun h' => absurd h' hi
      have h2 := Submodule.smul_mem _ (⟨z i, h i⟩ : Formalism.L2.Herm.intAf F E) h1
      rw [← rlc_single_smul, map_one, map_one, mul_one] at h2
      exact h2
end Formalism.L2.Col
