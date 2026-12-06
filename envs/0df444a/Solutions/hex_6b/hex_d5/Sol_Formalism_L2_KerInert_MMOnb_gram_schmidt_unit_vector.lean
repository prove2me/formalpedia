-- Prove2me | solution 1 for Formalism.L2.KerInert.MMOnb.gram_schmidt_unit_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T22:26:23.263652+00:00
-- url     : https://prove2.me/submissions/80259408-a6ec-4de0-81b8-72e47949d47f

import Definitions.hex_d5.hex_b1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMMOnb
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_a2.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GlobalOrthonormalBasisFour
import Theorems.hex_ed.hex_c4.Thm_Formalism_L2_KerInert_MMOnb_trace_natCast_mul
import Theorems.hex_d1.hex_22.Thm_Formalism_L2_KerInert_MMOnb_PZ_zero
import Theorems.hex_62.hex_3a.Thm_Formalism_L2_KerInert_MMOnb_unit_or_PZ
import Theorems.hex_a9.hex_61.Thm_Formalism_L2_KerInert_MMOnb_Zp_div_pow
import Theorems.hex_ab.hex_fe.Thm_Formalism_L2_KerInert_MMOnb_int_of_isIntegral
import Theorems.hex_5b.hex_86.Thm_Formalism_L2_KerInert_MMOnb_trace_rat_mul
import Theorems.hex_d6.hex_04.Thm_Formalism_L2_KerInert_MMOnb_tr_pos
import Theorems.hex_42.hex_7c.Thm_Formalism_L2_KerInert_MMOnb_oprj_orth
import Theorems.hex_00.hex_31.Thm_Formalism_L2_KerInert_MMOnb_oprj_mp
import Theorems.hex_dd.hex_5f.Thm_Formalism_L2_KerInert_MMOnb_coeK_nat
import Theorems.hex_ba.hex_9e.Thm_Formalism_L2_KerInert_MMOnb_coeK_rat
import Theorems.hex_59.hex_72.Thm_Formalism_L2_KerInert_MMOnb_div_mem
import Theorems.hex_d1.hex_93.Thm_Formalism_BasicNotions_factMMUnimodular
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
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
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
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
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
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
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.MMOnb
variable {D : D7}
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.FrobeniusOrbits
namespace Formalism.L2.KerInert.MMOnb
theorem _root_.solution : UnitVec := by
  intro D p _ hp5 hin k e h1 h2 h3 hk
  have hpp : p.Prime := Fact.out
  have hpd : Nat.Coprime (2 * D.host.d) p := by
    have hd : ¬ p ∣ D.host.d := by
      intro hd
      have h0 : (-(D.host.d : ℤ)) % (p : ℤ) = 0 :=
        Int.emod_eq_zero_of_dvd (Int.natCast_dvd_natCast.2 hd).neg_right
      rw [jacobiSym.mod_left, h0, jacobiSym.zero_left hpp.one_lt] at hin
      norm_num at hin
    have h2' : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd two_pos h; omega
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hpp]
    intro h
    rcases hpp.dvd_mul.1 h with h | h
    · exact h2' h
    · exact hd h
  choose u hu using h3
  choose s hs hsm using h1
  by_contra hcon

  have hval : ∀ z, InC D p e z → z ≠ 0 → ∃ q : ℚ, 0 < q ∧
      Algebra.trace D.host.K D.host.E (z * D.host.conj z) = ((q : ℚ) : D.host.K) ∧ Zp p q := by
    intro z hzC hz
    obtain ⟨⟨t, ht, htz⟩, -⟩ := hzC
    obtain ⟨q, hq, hqe⟩ := tr_pos D z hz
    refine ⟨q, hq, hqe, ?_⟩
    obtain ⟨ω, hω⟩ := (factMMUnimodular D.R D.host _).1 htz _ htz
    have e1 : (((ω : D.host.K)) : D.host.E) = ((t * t * q : ℚ) : D.host.E) := by
      have h := congrArg (fun y : D.host.K => (y : D.host.E)) hω
      rw [show (((ω : D.host.K)) : D.host.E) = ((algebraMap (𝓞 D.host.K) D.host.K ω : D.host.K) : D.host.E) from rfl, h,
        show D.host.conj ((t : D.host.E) * z) = (t : D.host.E) * D.host.conj z by rw [map_mul, map_natCast],
        show (t : D.host.E) * z * ((t : D.host.E) * D.host.conj z) = (t : D.host.E) * ((t : D.host.E) * (z * D.host.conj z)) by ring,
        trace_natCast_mul, trace_natCast_mul, hqe, IntermediateField.coe_mul, IntermediateField.coe_mul, coeK_nat, coeK_rat]
      push_cast
      ring
    have hI : IsIntegral ℤ (((ω : D.host.K)) : D.host.E) := by
      have h0 : IsIntegral ℤ (ω : D.host.K) := ω.2
      exact h0.map (IsScalarTower.toAlgHom ℤ D.host.K D.host.E)
    obtain ⟨m, hm⟩ := int_of_isIntegral D (t * t * q) (by rw [← e1]; exact hI)
    have ht0 : t ≠ 0 := by
      intro h0; have := ht; rw [h0, Nat.coprime_zero_left] at this; exact hpp.one_lt.ne' this
    have ht0' : (t : ℚ) ≠ 0 := by exact_mod_cast ht0
    refine ⟨m, t * t, fun h => (hpp.dvd_mul.1 h).elim (fun h' => ?_) (fun h' => ?_), ?_⟩
    · exact hpp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (Nat.coprime_comm.1 ht) h')
    · exact hpp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (Nat.coprime_comm.1 ht) h')
    · rw [← hm]; push_cast; field_simp

  have hPZ : ∀ z, InC D p e z → ∃ q : ℚ,
      Algebra.trace D.host.K D.host.E (z * D.host.conj z) = ((q : ℚ) : D.host.K) ∧ PZ p q := by
    intro z hzC
    by_cases hz : z = 0
    · exact ⟨0, by simp [hz], PZ_zero p⟩
    · obtain ⟨q, hq, hqe, hZ⟩ := hval z hzC hz
      rcases unit_or_PZ p hZ with h | h
      · exact absurd ⟨z, hzC.1, hzC.2, q, hq, h.1, h.2, hqe⟩ hcon
      · exact ⟨q, hqe, h⟩
  have hdiv : ∀ x, InC D p e x → InC D p e (x * (p : D.host.E)⁻¹) :=
    fun x hx => div_mem D p e u hpd s hs hsm h2 hu hPZ hx

  have hne : ∃ x0, InC D p e x0 ∧ x0 ≠ 0 := by
    by_contra hno
    push Not at hno
    have hall : ∀ y ∈ AAs D, oprj D e u y = 0 := fun y hy =>
      hno _ ⟨oprj_mp p s hs hsm hu y hy, oprj_orth h2 (fun i => ⟨(hu i).1, (hu i).2.2.2⟩) y⟩
    obtain ⟨a, ha, ha0⟩ : ∃ a ∈ AAs D, a ≠ 0 := by
      by_contra hz
      push Not at hz
      have h1mem : (1 : D.host.E) ∈ AAs D := (factMMUnimodular D.R D.host 1).2 (fun y hy => by
        rw [hz y hy, map_zero, mul_zero, map_zero]
        exact ⟨0, map_zero _⟩)
      exact one_ne_zero (hz 1 h1mem)
    have hW : ∀ y ∈ AAs D, y ∈ Submodule.span D.host.K (Set.range e) := by
      intro y hy
      have h0 := hall y hy
      unfold oprj at h0
      rw [sub_eq_zero] at h0
      rw [h0]
      refine Submodule.sum_mem _ (fun i _ => ?_)
      have : ((cf D e u y i : D.host.K) : D.host.E) * e i = cf D e u y i • e i := by
        rw [Algebra.smul_def]; rfl
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have htop : Submodule.span D.host.K (Set.range e) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hz : z = ∑ i, (integralBasis D.host.E).repr (a⁻¹ * z) i • (a * integralBasis D.host.E i) := by
        conv_lhs => rw [← mul_inv_cancel_left₀ ha0 z, ← (integralBasis D.host.E).sum_repr (a⁻¹ * z)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [mul_smul_comm]
      rw [hz]
      refine Submodule.sum_mem _ (fun i _ => Submodule.smul_of_tower_mem _ _ (hW _ ?_))
      rw [integralBasis_apply, mul_comm, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ ha
    have h1 := finrank_range_le_card (R := D.host.K) e
    rw [Set.finrank, htop, finrank_top, Fintype.card_fin] at h1
    omega
  obtain ⟨x0, hx0C, hx0⟩ := hne
  have hallC : ∀ j : ℕ, InC D p e (x0 * ((p : D.host.E) ^ j)⁻¹) := by
    intro j
    induction j with
    | zero => simpa using hx0C
    | succ j ih =>
      have := hdiv _ ih
      rwa [mul_assoc, ← mul_inv, ← pow_succ] at this
  obtain ⟨q0, hq0, hq0e, -⟩ := hval x0 hx0C hx0
  apply Zp_div_pow p hq0
  intro j
  have hp0 : (p : D.host.E) ≠ 0 := by exact_mod_cast hpp.ne_zero
  obtain ⟨qj, -, hqje, hZ⟩ := hval _ (hallC j) (mul_ne_zero hx0 (inv_ne_zero (pow_ne_zero _ hp0)))
  have hq : qj = q0 / (p : ℚ) ^ (2 * j) := by
    apply Rat.cast_injective (α := D.host.K)
    rw [← hqje]
    have e1 : x0 * ((p : D.host.E) ^ j)⁻¹ * D.host.conj (x0 * ((p : D.host.E) ^ j)⁻¹) =
        ((((p : ℚ) ^ (2 * j))⁻¹ : ℚ) : D.host.E) * (x0 * D.host.conj x0) := by
      rw [map_mul, map_inv₀, map_pow, map_natCast]
      push_cast
      ring
    rw [e1, trace_rat_mul, hq0e]
    push_cast
    ring
  rw [hq] at hZ
  exact hZ
end Formalism.L2.KerInert.MMOnb
