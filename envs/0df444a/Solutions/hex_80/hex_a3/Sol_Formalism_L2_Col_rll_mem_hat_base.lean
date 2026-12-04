-- Prove2me | solution 1 for Formalism.L2.Col.rll_mem_hat_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:31:25.793471+00:00
-- url     : https://prove2.me/submissions/a5335ef9-81de-4f64-95fa-8425fe42d369

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Theorems.hex_2e.hex_14.Thm_Formalism_L2_Col_rll_mem_baseLb
import Theorems.hex_0a.hex_e6.Thm_Formalism_L2_Col_rll_mem_idS_inf
import Theorems.hex_75.hex_ac.Thm_Formalism_L2_Col_rll_gen_mem
import Theorems.hex_57.hex_18.Thm_Formalism_L2_Col_rll_single_incl
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_b9.hex_75.Thm_Formalism_L2_DIV_resS_oToS
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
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
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
open Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (n : ℕ) [NeZero n] (ST : Finset (Pl E))
namespace Formalism.L2.Col
theorem _root_.solution (z : Fin n → E ⊗[F] Formalism.L2.Herm.Af F) :
    z ∈ Formalism.L2.Herm.hatL (F := F) (baseLb E n ST) ↔ ∃ y : Fin n → Formalism.L2.Herm.intAf F E,
      (∀ i, (y i : E ⊗[F] Formalism.L2.Herm.Af F) = z i) ∧ ∀ P ∈ ST, resS F P (y (lastIdx n)) = 0 := by
  constructor
  · intro hz
    unfold Formalism.L2.Herm.hatL latS at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨l, hl, rfl⟩ := hz
      obtain ⟨r, hr, hP⟩ := (rll_mem_baseLb n ST l).1 hl
      refine ⟨fun i => Formalism.L2.DIV.oToS F E (r i), fun i => ?_, fun P hPS => ?_⟩
      · show _ = inclE (F := F) (Formalism.L2.Herm.Af F) (l i)
        rw [← hr i]; rfl
      · rw [Formalism.L2.DIV.resS_oToS]; exact Ideal.Quotient.eq_zero_iff_mem.2 (hP P hPS)
    | zero => exact ⟨0, fun i => rfl, fun P _ => map_zero _⟩
    | add a b _ _ ha hb =>
      obtain ⟨y, hy, hyP⟩ := ha
      obtain ⟨y', hy', hyP'⟩ := hb
      refine ⟨y + y', fun i => ?_, fun P hP => ?_⟩
      · rw [Pi.add_apply, Pi.add_apply, ← hy, ← hy']; rfl
      · rw [Pi.add_apply, map_add, hyP P hP, hyP' P hP, add_zero]
    | smul s a _ ha =>
      obtain ⟨y, hy, hyP⟩ := ha
      refine ⟨fun i => s * y i, fun i => ?_, fun P hP => ?_⟩
      · rw [Pi.smul_apply, ← hy]; rfl
      · rw [map_mul, hyP P hP, mul_zero]
  · rintro ⟨y, hy, hyP⟩
    have hz : z = ∑ i, (Pi.single i (z i) : Fin n → E ⊗[F] Formalism.L2.Herm.Af F) := (Finset.univ_sum_single z).symm
    rw [hz]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : i = lastIdx n
    · subst hi
      have ht := rll_mem_idS_inf ST _ hyP
      rw [← hy]
      generalize y (lastIdx n) = t at ht
      unfold Formalism.L2.DIV.idS Ideal.map at ht
      induction ht using Submodule.span_induction with
      | mem t ht =>
        obtain ⟨a, ha, rfl⟩ := ht
        have hl : (Pi.single (lastIdx n) (algebraMap (𝓞 E) E a) : Fin n → E) ∈ baseLb E n ST := by
          refine (rll_mem_baseLb n ST _).2 ⟨Pi.single (lastIdx n) a, fun i => ?_, fun P hP => ?_⟩
          · by_cases h : i = lastIdx n
            · subst h; simp
            · simp [h]
          · rw [Pi.single_eq_same]; exact (Submodule.mem_finsetInf.1 ha) P hP
        have := rll_gen_mem (F := F) n hl
        rw [rll_single_incl] at this
        exact this
      | zero =>
        rw [ZeroMemClass.coe_zero, Pi.single_zero]; exact Submodule.zero_mem _
      | add a b _ _ ha hb =>
        rw [AddMemClass.coe_add, Pi.single_add]; exact Submodule.add_mem _ ha hb
      | smul s a _ ha =>
        have e : (Pi.single (lastIdx n) (((s • a : Formalism.L2.Herm.intAf F E)) : E ⊗[F] Formalism.L2.Herm.Af F) :
            Fin n → E ⊗[F] Formalism.L2.Herm.Af F) = s • Pi.single (lastIdx n) (a : E ⊗[F] Formalism.L2.Herm.Af F) := by
          rw [← Pi.single_smul]; rfl
        rw [e]; exact Submodule.smul_mem _ _ ha
    · have hl : (Pi.single i (1 : E) : Fin n → E) ∈ baseLb E n ST := by
        refine (rll_mem_baseLb n ST _).2 ⟨Pi.single i 1, fun j => ?_, fun P _ => ?_⟩
        · by_cases h : j = i
          · subst h; simp
          · simp [h]
        · rw [Pi.single_eq_of_ne (Ne.symm hi)]; exact zero_mem _
      have h1 := rll_gen_mem (F := F) n hl
      rw [rll_single_incl, map_one] at h1
      have e : (Pi.single i (z i) : Fin n → E ⊗[F] Formalism.L2.Herm.Af F) =
          y i • (Pi.single i (1 : E ⊗[F] Formalism.L2.Herm.Af F) : Fin n → E ⊗[F] Formalism.L2.Herm.Af F) := by
        rw [← Pi.single_smul, ← hy]
        congr 1
        show _ = (y i : E ⊗[F] Formalism.L2.Herm.Af F) * 1
        rw [mul_one]
      rw [e]; exact Submodule.smul_mem _ _ h1
end Formalism.L2.Col
