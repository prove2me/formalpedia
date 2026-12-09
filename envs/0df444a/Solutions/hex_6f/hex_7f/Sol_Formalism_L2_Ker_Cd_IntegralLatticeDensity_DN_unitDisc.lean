-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.IntegralLatticeDensity.DN.unitDisc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T00:03:01.783394+00:00
-- url     : https://prove2.me/submissions/46762ad6-5d8b-4a3e-9478-40d91dec8b88

import Mathlib
import Definitions.hex_83.hex_4d.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData
import Definitions.hex_0f.hex_be.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_LinkThIndep
import Definitions.hex_2e.hex_16.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_LinkThU
import Definitions.hex_f7.hex_56.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_DetIdealsKernelNormOne
import Theorems.hex_33.hex_4f.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_DN_adj_step
import Theorems.hex_9e.hex_be.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_DN_spanPow
import Theorems.hex_2b.hex_f8.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_DN_cS_span
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a9.hex_74.Thm_Formalism_L2_Col_IsOver_conj
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_6d.hex_e4.Thm_Formalism_L2_Col_ZSubHasBlocks_mono
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_f2.hex_3f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_norm_independent_of_bounds
import Theorems.hex_91.hex_96.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_norm_unitary_invariant_of_bounds
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e7.hex_ae.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_CU_cS_span
import Theorems.hex_09.hex_e3.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_CU_conj_conj
import Theorems.hex_3f.hex_c9.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_CU_mem_cS
import Theorems.hex_ef.hex_5b.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_FL_sd_bounds
import Theorems.hex_42.hex_9c.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_theta_norm_unitary_invariant_of_bounds
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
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
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.IntegralLatticeDensity Formalism.L2.Ker.Cd.IntegralLatticeDensity.DN
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity hiding CMConjEmb CMTransitive DedekindFactor LinkChi LinkPer LinkThIndep LinkThU LinkThUFam ThetaNormIndependent theta_norm_independent_of_bounds th22U theta_norm_unitary_invariant_of_bounds
open NumberField Formalism.BasicNotions Matrix nonZeroDivisors FractionalIdeal
open Formalism.L2.Ker.Cd.TaylorLogMetric
open Formalism.MainNotions.TaylorLogMetric hiding admitted AdmittedStatements AllSplit CoefIn DataIn DualB EqAt EqAway FamE Hf IdE InProd Iop IsChi IsComb IsCurveIdeal IsDiscriminantTwelfthRootOfIdealLattice IsFrobC IsIdem JetsInt La LocBasis LocBasisW Mono N1 NNBasis OrthoBasisW Orthonormal Pos Qd QdB Stmt TVar TVarB Th ThSp Tor TorsPrime U VC Wop XiF YYl adm1 al atLog chK chg chgB coordV der detId logDerivativeAtOne ellT embT embV eq22 fF fnConj hYY hh homL int22 jet kap lamOf letterOf liftY logOmVal meanLogNormSq meanLogOm mmM mom22 LargerSupportMomentCondition mono normSq pSer pairN per22 posEmb posG aux₃ pull qH sE sgm str22 tauEmb tauSg taylor th22 tor0 torConj vec22 vecN wPh zB
variable (D : Car)
namespace Formalism.L2.Ker.Cd.IntegralLatticeDensity.DN
theorem _root_.solution : UnitDisc D := by
  let _ := D.host.cmStar
  intro N L hL
  obtain ⟨m, hm0, hup, hlow⟩ := FL.sd_bounds D L hL
  set G : Set D.host.E := {x | ∃ U : Matrix (Fin N) (Fin N) D.host.E,
    (∀ j, (fun i => U i j) ∈ L) ∧ x = U.det} with hG
  have hvol : vol D L = Submodule.span (𝓞 D.host.E) G := rfl
  have hmE : (m : D.host.E) ≠ 0 := Int.cast_ne_zero.mpr hm0
  set c : D.host.E := ((m : D.host.E) ^ N)⁻¹ with hc
  have hcc : D.host.conj c = c := by simp [hc, map_inv₀, map_pow, map_intCast]
  have hmN : (m : D.host.E) ^ N ∈ G := by
    refine ⟨Matrix.diagonal (fun _ => (m : D.host.E)), fun j => ?_, by simp [det_diagonal]⟩
    have h1 := hlow (Pi.single j 1) (fun i => by
      by_cases h : i = j
      · subst h; simpa using isIntegral_one
      · simpa [Pi.single_apply, h] using isIntegral_zero)
    convert h1 using 1
    funext i
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have hGle : vol D L ≤ Submodule.span (𝓞 D.host.E) {c} := by
    rw [hvol, Submodule.span_le]
    rintro _ ⟨U, hU, rfl⟩
    have hint : ∀ i j, IsIntegral ℤ ((m : D.host.E) * U i j) := fun i j => hup _ (hU j) i
    let M' : Matrix (Fin N) (Fin N) (𝓞 D.host.E) := Matrix.of fun i j => ⟨_, hint i j⟩
    have e : M'.map (algebraMap (𝓞 D.host.E) D.host.E) = (m : D.host.E) • U := by
      ext i j; rfl
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    refine ⟨M'.det, ?_⟩
    rw [Algebra.smul_def, RingHom.map_det]
    change (M'.map (algebraMap _ _)).det * c = U.det
    rw [e, det_smul, Fintype.card_fin, hc, mul_comm, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hmE), one_mul]
  have hMle : CU.cS D (vol D L) ≤ Submodule.span (𝓞 D.host.E) {c} := by
    intro x hx
    rw [CU.mem_cS] at hx
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hGle hx)
    refine Submodule.mem_span_singleton.mpr ⟨CU.conjO D a, ?_⟩
    have h2 := congrArg D.host.conj ha
    rwa [CU.conj_smul, hcc, CU.conj_conj] at h2
  let Lf : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E :=
    ⟨vol D L, isFractional_of_le (J := spanSingleton _ c) (by rw [coe_spanSingleton]; exact hGle)⟩
  let Mf : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E :=
    ⟨CU.cS D (vol D L), isFractional_of_le (J := spanSingleton _ c)
      (by rw [coe_spanSingleton]; exact hMle)⟩
  have hmL : (m : D.host.E) ^ N ∈ vol D L := Submodule.subset_span hmN
  have hmM : (m : D.host.E) ^ N ∈ CU.cS D (vol D L) := by
    rw [CU.mem_cS, map_pow, map_intCast]; exact hmL
  have hMf0 : Mf ≠ 0 := by
    intro h
    have h1 : (m : D.host.E) ^ N ∈ (Mf : Submodule (𝓞 D.host.E) D.host.E) := hmM
    rw [h, coe_zero, Submodule.mem_bot] at h1
    exact pow_ne_zero _ hmE h1
  have hMS : (Mf : Submodule (𝓞 D.host.E) D.host.E) = Submodule.span _ (D.host.conj '' G) :=
    cS_span D G
  have key : (Mf : Submodule (𝓞 D.host.E) D.host.E) ^ (N - 1) *
      ((Mf⁻¹ : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) : Submodule (𝓞 D.host.E) D.host.E) ^ N ≤
        vol D L := by
    refine (mul_le_mul' (spanPow Mf hMf0 _ hMS (N - 1)) le_rfl).trans ?_
    have hp : ((Mf⁻¹ : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) : Submodule (𝓞 D.host.E) D.host.E) ^ N =
        ∏ _i : Fin N, Submodule.span (𝓞 D.host.E)
          (((Mf⁻¹ : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) : Submodule (𝓞 D.host.E) D.host.E) :
            Set D.host.E) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Submodule.span_eq]
    rw [hp, Submodule.prod_span, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨_, ⟨_, ⟨U, hU, rfl⟩, rfl⟩, rfl⟩, b, hb, rfl⟩
    obtain ⟨g, hg, rfl⟩ := (Set.mem_fintype_prod _ _).mp hb
    refine adj_step D L hL U hU g fun i y hy => ?_
    have h1 := (mem_inv_iff hMf0).mp (hg i) y hy
    rwa [← mem_coe, coe_one] at h1
  have key' : Mf ^ (N - 1) * Mf⁻¹ ^ N ≤ Lf := by
    rw [← coe_le_coe, coe_mul, coe_pow, coe_pow]; exact key
  have hfin : (1 : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) ≤ Lf * Mf := by
    rcases N with _ | n
    · have h1 : (1 : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) ≤ Lf := by
        simpa using key'
      have h2 : (1 : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) ≤ Mf := by
        rw [FractionalIdeal.one_le, ← mem_coe]
        have h5 : (1 : D.host.E) ∈ CU.cS D (vol D L) := by simpa using hmM
        exact h5
      calc (1 : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) = 1 * 1 := (one_mul 1).symm
        _ ≤ Lf * Mf := mul_le_mul' h1 h2
    · have h3 : Mf ^ (n + 1 - 1) * Mf⁻¹ ^ (n + 1) = Mf⁻¹ := by
        rw [Nat.add_sub_cancel, inv_pow, pow_succ, mul_inv, ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero _ hMf0), one_mul]
      rw [h3] at key'
      calc (1 : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) = Mf⁻¹ * Mf := (inv_mul_cancel₀ hMf0).symm
        _ ≤ Lf * Mf := mul_le_mul' key' le_rfl
  have h4 := coe_le_coe.mpr hfin
  rw [coe_one, coe_mul] at h4
  exact h4
end Formalism.L2.Ker.Cd.IntegralLatticeDensity.DN
