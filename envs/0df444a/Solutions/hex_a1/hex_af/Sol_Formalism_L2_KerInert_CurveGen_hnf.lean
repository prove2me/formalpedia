-- Prove2me | solution 1 for Formalism.L2.KerInert.CurveGen.hnf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T02:38:35.008145+00:00
-- url     : https://prove2.me/submissions/468c5d77-f9a7-4384-8fd7-f8fc67fcf073

import Mathlib
import Definitions.hex_8f.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementCurve
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Definitions.hex_14.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuadraticDedekindZeta_LocOdd
import Definitions.hex_91.hex_2a.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_HalfTorsionNotMemCmLattice
import Theorems.hex_ad.hex_f9.Thm_Formalism_L2_KerInert_CurveGen_om_sq
import Theorems.hex_90.hex_4b.Thm_Formalism_L2_KerInert_CurveGen_bw_repr
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_68.hex_15.Thm_Formalism_L2_Col_CoordAt_sub_mem
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_ce.hex_e9.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_ht_pos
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
import Theorems.hex_17.hex_bd.Thm_P2M_PI_ClassNumImQ_ZetaNonvanishing__Loc_basis_841a4868ec36
import Theorems.hex_ce.hex_9a.Thm_P2M_PI_ClassNumImQ_ZetaNonvanishing__Loc_coeff_unique_91ff815ab897
import Theorems.hex_78.hex_02.Thm_P2M_PI_ClassNumImQ_ZetaNonvanishing__Loc_om_coe_5fa917f41074
import Theorems.hex_5a.hex_7a.Thm_PI_KLW_Unimod_add_mem
import Theorems.hex_83.hex_18.Thm_PI_KLW_Unimod_smul_mem
import Theorems.hex_83.hex_e8.Thm_PI_KLW_Unimod_sub_mem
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
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.CurveGen
open PI.ClassNumImQ.ZetaNonvanishing₂.Loc (om om_coe basis coeff_unique)
variable {d : ℕ} {K : Type} [Field K] [NumberField K] {b : K}
namespace Formalism.L2.KerInert.CurveGen
theorem _root_.solution (hq : PI.ClassNumImQ.QuadData d K b) (m : ℤ) (hm : (d : ℤ) + 1 = 4 * m) (cc : Ideal (𝓞 K)) (hcc : cc ≠ ⊥) :
    ∃ (g a : ℕ) (k : ℤ), 0 < g ∧ 0 < a ∧ (a : ℤ) ∣ k * k + k + m ∧
      (∀ x : 𝓞 K, x ∈ cc ↔ ∃ u v : ℤ, x = (g : 𝓞 K) * ((u : 𝓞 K) * a + (v : 𝓞 K) * ((k : 𝓞 K) + om hq))) ∧
      Ideal.absNorm cc = g ^ 2 * a := by
  classical
  have hω : om hq * om hq = om hq - (m : 𝓞 K) := om_sq hq m hm
  have hN0 : Ideal.absNorm cc ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact hcc
  have hNmem : ((Ideal.absNorm cc : ℕ) : 𝓞 K) ∈ cc := Ideal.absNorm_mem cc
  have hP1 : ∃ n : ℕ, 0 < n ∧ ∃ r : ℤ, ((r : 𝓞 K) + (n : 𝓞 K) * om hq) ∈ cc :=
    ⟨Ideal.absNorm cc, Nat.pos_of_ne_zero hN0, 0, by simpa using cc.mul_mem_right (om hq) hNmem⟩
  obtain ⟨g, ⟨hg, r₀, hx₀⟩, hgmin⟩ : ∃ g : ℕ, (0 < g ∧ ∃ r : ℤ, ((r : 𝓞 K) + (g : 𝓞 K) * om hq) ∈ cc) ∧
      ∀ n < g, ¬ (0 < n ∧ ∃ r : ℤ, ((r : 𝓞 K) + (n : 𝓞 K) * om hq) ∈ cc) :=
    ⟨Nat.find hP1, Nat.find_spec hP1, fun n hn => Nat.find_min hP1 hn⟩
  have claim1 : ∀ r s : ℤ, ((r : 𝓞 K) + (s : 𝓞 K) * om hq) ∈ cc → (g : ℤ) ∣ s := by
    intro r s hx
    have hgz : (0 : ℤ) < g := by exact_mod_cast hg
    have ht0 : 0 ≤ s % g := Int.emod_nonneg _ hgz.ne'
    have ht1 : s % g < g := Int.emod_lt_of_pos _ hgz
    have hs' : s = s % (g : ℤ) + (g : ℤ) * (s / (g : ℤ)) := by
      exact (EuclideanDomain.mod_add_div s (g : ℤ)).symm
    have hsK : ((s : ℤ) : 𝓞 K) = ((s % g : ℤ) : 𝓞 K) + ((g : ℤ) : 𝓞 K) * ((s / g : ℤ) : 𝓞 K) := by
      exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 K) hs'
    have hmem : ((r - s / g * r₀ : ℤ) : 𝓞 K) + ((s % g : ℤ) : 𝓞 K) * om hq ∈ cc := by
      have h := cc.sub_mem hx (cc.mul_mem_left ((s / g : ℤ) : 𝓞 K) hx₀)
      convert h using 1
      push_cast at hsK ⊢
      linear_combination (-(om hq)) * hsK
    by_contra hndvd
    have ht_pos : 0 < s % g := by
      rcases ht0.lt_or_eq with h | h
      · exact h
      · exact absurd (Int.dvd_of_emod_eq_zero h.symm) hndvd
    have e : (((s % g).toNat : ℕ) : 𝓞 K) = ((s % g : ℤ) : 𝓞 K) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg ht0]
    exact hgmin (s % g).toNat (by omega) ⟨by omega, r - s / g * r₀, by rw [e]; exact hmem⟩
  have hP2 : ∃ n : ℕ, 0 < n ∧ (n : 𝓞 K) ∈ cc := ⟨_, Nat.pos_of_ne_zero hN0, hNmem⟩
  obtain ⟨A, ⟨hA, hAmem⟩, hAmin⟩ : ∃ A : ℕ, (0 < A ∧ (A : 𝓞 K) ∈ cc) ∧ ∀ n < A, ¬ (0 < n ∧ (n : 𝓞 K) ∈ cc) :=
    ⟨Nat.find hP2, Nat.find_spec hP2, fun n hn => Nat.find_min hP2 hn⟩
  have claim2 : ∀ r : ℤ, ((r : ℤ) : 𝓞 K) ∈ cc → (A : ℤ) ∣ r := by
    intro r hr
    have hAz : (0 : ℤ) < A := by exact_mod_cast hA
    have ht0 : 0 ≤ r % A := Int.emod_nonneg _ hAz.ne'
    have ht1 : r % A < A := Int.emod_lt_of_pos _ hAz
    have hr' : r = r % (A : ℤ) + (A : ℤ) * (r / (A : ℤ)) := by
      exact (EuclideanDomain.mod_add_div r (A : ℤ)).symm
    have hrK : ((r : ℤ) : 𝓞 K) = ((r % A : ℤ) : 𝓞 K) + ((A : ℤ) : 𝓞 K) * ((r / A : ℤ) : 𝓞 K) := by
      exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 K) hr'
    have hmem : ((r % A : ℤ) : 𝓞 K) ∈ cc := by
      have h := cc.sub_mem hr (cc.mul_mem_left ((r / A : ℤ) : 𝓞 K) hAmem)
      convert h using 1
      push_cast at hrK ⊢
      linear_combination (-1 : 𝓞 K) * hrK
    by_contra hndvd
    have ht_pos : 0 < r % A := by
      rcases ht0.lt_or_eq with h | h
      · exact h
      · exact absurd (Int.dvd_of_emod_eq_zero h.symm) hndvd
    have e : (((r % A).toNat : ℕ) : 𝓞 K) = ((r % A : ℤ) : 𝓞 K) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg ht0]
    exact hAmin (r % A).toNat (by omega) ⟨by omega, by rw [e]; exact hmem⟩
  have hgA : (g : ℤ) ∣ (A : ℤ) := claim1 0 A (by simpa using cc.mul_mem_right (om hq) hAmem)
  have hgr : (g : ℤ) ∣ r₀ := by
    have h := cc.mul_mem_left (om hq) hx₀
    have h2 : ((-(g * m) : ℤ) : 𝓞 K) + ((r₀ + g : ℤ) : 𝓞 K) * om hq ∈ cc := by
      convert h using 1
      push_cast
      linear_combination (-(g : 𝓞 K)) * hω
    have h3 := claim1 _ _ h2
    have h4 : (g : ℤ) ∣ (r₀ + g) - g := dvd_sub h3 (dvd_refl _)
    simpa using h4
  have hgA' : g ∣ A := by exact_mod_cast hgA
  obtain ⟨a, rfl⟩ := hgA'
  have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hA)
  obtain ⟨k, rfl⟩ := hgr
  have hmemiff : ∀ x : 𝓞 K, x ∈ cc ↔
      ∃ u v : ℤ, x = (g : 𝓞 K) * ((u : 𝓞 K) * a + (v : 𝓞 K) * ((k : 𝓞 K) + om hq)) := by
    intro x
    constructor
    · intro hx
      obtain ⟨r, s, rfl⟩ := basis hq x
      obtain ⟨v, rfl⟩ := claim1 r s hx
      have hr : ((r - v * (g * k) : ℤ) : 𝓞 K) ∈ cc := by
        have h := cc.sub_mem hx (cc.mul_mem_left ((v : ℤ) : 𝓞 K) hx₀)
        convert h using 1
        push_cast
        ring
      obtain ⟨u, hu⟩ := claim2 _ hr
      refine ⟨u, v, ?_⟩
      have hr2 : r = (g : ℤ) * a * u + v * (g * k) := by
        push_cast at hu
        linear_combination hu
      rw [hr2]
      push_cast
      ring
    · rintro ⟨u, v, rfl⟩
      have h := cc.add_mem (cc.mul_mem_left ((u : ℤ) : 𝓞 K) hAmem) (cc.mul_mem_left ((v : ℤ) : 𝓞 K) hx₀)
      convert h using 1
      push_cast
      ring
  have hdiv : (a : ℤ) ∣ k * k + k + m := by
    have h := cc.mul_mem_left (om hq) hx₀
    obtain ⟨u, v, huv⟩ := (hmemiff _).1 h
    have e1 : ((g * (-m) : ℤ) : 𝓞 K) + ((g * (k + 1) : ℤ) : 𝓞 K) * om hq =
        ((g * (u * a + v * k) : ℤ) : 𝓞 K) + ((g * v : ℤ) : 𝓞 K) * om hq := by
      push_cast at huv ⊢
      linear_combination huv - (g : 𝓞 K) * hω
    obtain ⟨e2, e3⟩ := coeff_unique hq e1
    have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
    have e4 : -m = u * a + v * k := mul_left_cancel₀ hg0 e2
    have e5 : k + 1 = v := mul_left_cancel₀ hg0 e3
    subst e5
    exact ⟨-u, by linear_combination (-1 : ℤ) * e4⟩
  set w : Fin 2 → cc := ![⟨((g * a : ℕ) : 𝓞 K), hAmem⟩, ⟨((g * k : ℤ) : 𝓞 K) + (g : 𝓞 K) * om hq, hx₀⟩] with hw
  have hli : LinearIndependent ℤ w := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h := congrArg Subtype.val hst
    simp [zsmul_eq_mul] at h
    have e : ((s * (g * a) + t * (g * k) : ℤ) : 𝓞 K) + ((t * g : ℤ) : 𝓞 K) * om hq =
        ((0 : ℤ) : 𝓞 K) + ((0 : ℤ) : 𝓞 K) * om hq := by
      push_cast at h ⊢
      linear_combination h
    obtain ⟨e1, e2⟩ := coeff_unique hq e
    have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
    have ha0 : (a : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
    have ht : t = 0 := by
      rcases mul_eq_zero.mp e2 with h5 | h5
      · exact h5
      · exact absurd h5 hg0
    subst ht
    refine ⟨?_, rfl⟩
    have h6 : s * (g * a) = 0 := by simpa using e1
    rcases mul_eq_zero.mp h6 with h7 | h7
    · exact h7
    · exact absurd h7 (mul_ne_zero hg0 ha0)
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range w) := by
    rintro ⟨y, hy⟩ -
    obtain ⟨u, v, rfl⟩ := (hmemiff y).1 hy
    have h1 : w 0 ∈ Submodule.span ℤ (Set.range w) := Submodule.subset_span (Set.mem_range_self 0)
    have h2 : w 1 ∈ Submodule.span ℤ (Set.range w) := Submodule.subset_span (Set.mem_range_self 1)
    have h3 := Submodule.add_mem _ (Submodule.smul_mem _ u h1) (Submodule.smul_mem _ v h2)
    convert h3 using 1
    apply Subtype.ext
    simp [hw, zsmul_eq_mul]
    ring
  have hbI0 : ((Module.Basis.mk hli hsp 0 : cc) : 𝓞 K) = ((g * a : ℤ) : 𝓞 K) + ((0 : ℤ) : 𝓞 K) * om hq := by
    simp [hw]
  have hbI1 : ((Module.Basis.mk hli hsp 1 : cc) : 𝓞 K) = ((g * k : ℤ) : 𝓞 K) + ((g : ℤ) : 𝓞 K) * om hq := by
    simp [hw]
  have hdet := Ideal.natAbs_det_basis_change (bw hq) cc (Module.Basis.mk hli hsp)
  have hdet2 : (bw hq).det (Subtype.val ∘ Module.Basis.mk hli hsp) = ((g * a : ℤ)) * g := by
    rw [Module.Basis.det_apply, Matrix.det_fin_two]
    simp only [Module.Basis.toMatrix_apply, Function.comp_apply]
    rw [hbI0, hbI1, (bw_repr hq _ _).1, (bw_repr hq _ _).2, (bw_repr hq _ _).1, (bw_repr hq _ _).2]
    ring
  have hnorm : Ideal.absNorm cc = g ^ 2 * a := by
    rw [← hdet, hdet2]
    rw [show ((g * a : ℤ)) * g = ((g ^ 2 * a : ℕ) : ℤ) by push_cast; ring]
    exact Int.natAbs_cast _
  exact ⟨g, a, k, hg, ha, hdiv, hmemiff, hnorm⟩
end Formalism.L2.KerInert.CurveGen
