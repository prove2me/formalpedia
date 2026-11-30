-- Prove2me | solution 1 for PI.IntegralDiscriminantMembership.oBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:10:27.424649+00:00
-- url     : https://prove2.me/submissions/07a30e58-e0fd-496b-8053-fd6705baf0d2

import Mathlib
import Definitions.hex_53.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGDict
import Definitions.hex_0e.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityUnderRingMap_MemIntegerOfIsIntegralMap
import Theorems.hex_35.hex_4b.Thm_PI_IntegralDiscriminantMembership_mem_O_iff
import Theorems.hex_81.hex_ee.Thm_PI_IntegralDiscriminantMembership_exists_omega0
import Theorems.hex_91.hex_1a.Thm_PI_IntegralDiscriminantMembership_disc_ne_zero
import Theorems.hex_e4.hex_5b.Thm_PI_IntegralDiscriminantMembership_coords_unique
import Theorems.hex_a5.hex_ff.Thm_PI_IntegralDiscriminantMembership_coords_exist
import Theorems.hex_e9.hex_7f.Thm_PI_IntegralDiscriminantMembership_four_mem
import Theorems.hex_7e.hex_2f.Thm_PI_IntegralDiscriminantMembership_bD_mem
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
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
open ValuativeRel
open PI PI.IntegralDiscriminantMembership
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
namespace PI.IntegralDiscriminantMembership
theorem _root_.solution {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E) (hOK : M.OK) :
    ∃ ω ∈ M.L.O, ω ∉ Set.range (algebraMap F E) ∧
      ∀ x ∈ M.L.O, ∃! p : 𝒪[F] × 𝒪[F], x = algebraMap F E (p.1 : F) + algebraMap F E (p.2 : F) * ω := by
  have := hOK.loc
  obtain ⟨w, hw, hwn⟩ := exists_omega0 M
  obtain ⟨⟨t, ht⟩, ⟨n0, hn⟩⟩ := (mem_O_iff M w).mp hw
  have hD0 : (t : F) ^ 2 - 4 * n0 ≠ 0 := disc_ne_zero M hwn ht hn
  have hDO : (t : F) ^ 2 - 4 * n0 ∈ 𝒪[F] := sub_mem (pow_mem t.2 2) (mul_mem four_mem n0.2)
  let D : F := (t : F) ^ 2 - 4 * n0
  let J : Ideal 𝒪[F] :=
    { carrier := {c | ∃ a : F, algebraMap F E a + algebraMap F E ((c : F) / D) * w ∈ M.L.O}
      add_mem' := by
        rintro c1 c2 ⟨a1, h1⟩ ⟨a2, h2⟩
        refine ⟨a1 + a2, ?_⟩
        convert add_mem h1 h2 using 1
        simp only [Subring.coe_add, add_div, map_add]
        ring
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro r c ⟨a, h⟩
        refine ⟨r * a, ?_⟩
        convert mul_mem ((alg_mem_O M).mpr r.2) h using 1
        simp only [smul_eq_mul, Subring.coe_mul, mul_div_assoc, map_mul]
        ring }
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal J).principal
  have hDJ : (⟨D, hDO⟩ : 𝒪[F]) ∈ J := ⟨0, by
    show algebraMap F E 0 + algebraMap F E (D / D) * w ∈ M.L.O
    rw [div_self hD0, map_zero, map_one, zero_add, one_mul]; exact hw⟩
  have hgJ : g ∈ J := hg ▸ Submodule.mem_span_singleton_self g
  have hg0 : (g : F) ≠ 0 := by
    intro h0
    have h1 := hDJ
    rw [hg, Ideal.mem_span_singleton'] at h1
    obtain ⟨r, hr⟩ := h1
    have h2 := congrArg Subtype.val hr
    rw [Subring.coe_mul, h0, mul_zero] at h2
    exact hD0 h2.symm
  obtain ⟨ag, hag⟩ := hgJ
  refine ⟨_, hag, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    have h1 := coords_unique M hwn (a := c) (b := 0) (a' := ag) (b' := (g : F) / D)
      (by rw [map_zero, zero_mul, add_zero, hc])
    rcases div_eq_zero_iff.mp h1.2.symm with h | h
    · exact hg0 h
    · exact hD0 h
  · intro x hx
    obtain ⟨a, b, rfl⟩ := coords_exist M hwn x
    have hbD : b * D ∈ 𝒪[F] := bD_mem M ht hn t.2 n0.2 hx
    have hcJ : (⟨b * D, hbD⟩ : 𝒪[F]) ∈ J := ⟨a, by
      show algebraMap F E a + algebraMap F E (b * D / D) * w ∈ M.L.O
      rwa [mul_div_cancel_right₀ b hD0]⟩
    rw [hg, Ideal.mem_span_singleton'] at hcJ
    obtain ⟨r, hr⟩ := hcJ
    have hr' : (r : F) * g = b * D := congrArg Subtype.val hr
    have hb : b = r * ((g : F) / D) := by
      rw [← mul_div_assoc, hr', mul_div_cancel_right₀ b hD0]
    have hp1 : a - r * ag ∈ 𝒪[F] := by
      have hmem := sub_mem hx (mul_mem ((alg_mem_O M).mpr r.2) hag)
      have e : algebraMap F E a + algebraMap F E b * w - algebraMap F E (r : F) *
          (algebraMap F E ag + algebraMap F E ((g : F) / D) * w) = algebraMap F E (a - r * ag) := by
        rw [hb]; simp only [map_sub, map_mul]; ring
      rw [e] at hmem
      exact (alg_mem_O M).mp hmem
    refine ⟨(⟨a - r * ag, hp1⟩, r), ?_, ?_⟩
    · show algebraMap F E a + algebraMap F E b * w = algebraMap F E (a - r * ag) +
        algebraMap F E (r : F) * (algebraMap F E ag + algebraMap F E ((g : F) / D) * w)
      rw [hb]; simp only [map_sub, map_mul]; ring
    · rintro ⟨p1, p2⟩ hp
      have e : algebraMap F E (p1 : F) + algebraMap F E (p2 : F) *
          (algebraMap F E ag + algebraMap F E ((g : F) / D) * w) =
          algebraMap F E ((p1 : F) + p2 * ag) + algebraMap F E ((p2 : F) * ((g : F) / D)) * w := by
        simp only [map_add, map_mul]; ring
      have hp' := hp
      simp only at hp'
      rw [e] at hp'
      obtain ⟨h1, h2⟩ := coords_unique M hwn hp'
      rw [hb] at h2
      have hp2 : (p2 : F) = r := (mul_right_cancel₀ (div_ne_zero hg0 hD0) h2).symm
      have hp1' : (p1 : F) = a - r * ag := by rw [h1, hp2]; ring
      exact Prod.ext (Subtype.ext hp1') (Subtype.ext hp2)
end PI.IntegralDiscriminantMembership
