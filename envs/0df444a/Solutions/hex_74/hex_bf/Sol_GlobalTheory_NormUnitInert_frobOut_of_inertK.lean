-- Prove2me | solution 1 for GlobalTheory.NormUnitInert.frobOut_of_inertK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:28:04.426276+00:00
-- url     : https://prove2.me/submissions/b10c7b29-ff7f-438e-994c-75f52c36b680

import Mathlib
import Definitions.hex_31.hex_31.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SameOffRefl
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_22.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormProdCmEmbeddingsEqOneOfInert
import Theorems.hex_44.hex_56.Thm_Formalism_BasicNotions_Host_sqrtMinusD_sq
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_f1.hex_a7.Thm_Formalism_FrobeniusOrbits_hostE_isGalois
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_61.hex_7d.Thm_Formalism_HC_HostAx_hostE_isGalois
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b7.hex_66.Thm_Formalism_L2_Col_IsUnifW_irreducible
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_50.hex_bb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_ne_zero
import Theorems.hex_4a.hex_e7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TmLin_apply
import Theorems.hex_64.hex_3b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TminusLin_apply
import Theorems.hex_8f.hex_d5.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtLinF_apply
import Theorems.hex_4f.hex_7c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtLin_apply
import Theorems.hex_ab.hex_c8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtuLin_apply
import Theorems.hex_ae.hex_1c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ZopLin_apply
import Theorems.hex_27.hex_da.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ecalLin_apply
import Theorems.hex_de.hex_ec.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_ne_zero
import Theorems.hex_df.hex_d7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_yvLin_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_77.hex_27.Thm_Formalism_MainNotions_UnusedSlot33_HK_sigmaOf_fix_K
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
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
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TmLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TminusLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtLinF_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtuLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.ZopLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.ecalLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.yvLin_apply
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
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.FrobeniusOrbits
open scoped TensorProduct
open GlobalTheory GlobalTheory.NormUnitInert
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Pointwise
variable {D : D7}
set_option maxHeartbeats 400000
namespace GlobalTheory.NormUnitInert
theorem _root_.solution {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hI : Formalism.MainNotions.GL3Theta.InertK D p) : FrobOut D p := by
  classical
  let G := 𝓞 D.host.E ≃ₐ[ℤ] 𝓞 D.host.E
  have hGal : IsGalois ℚ D.host.E := D.host.hostE_isGalois
  have hInv : Algebra.IsInvariant ℤ (𝓞 D.host.E) G := Algebra.isInvariant_of_isGalois' ℤ ℚ D.host.E (𝓞 D.host.E)
  have hFin : Finite G := Finite.of_equiv _ (galRestrict ℤ ℚ D.host.E (𝓞 D.host.E)).toEquiv
  have hcomm : ∀ σ τ : G, σ * τ = τ * σ := by
    intro σ τ
    apply (galRestrict ℤ ℚ D.host.E (𝓞 D.host.E)).symm.injective
    apply (D.host.gal).injective
    simp only [map_mul]
    exact mul_comm _ _

  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hPmax : (Ideal.span {(p : ℤ)}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hpZ.irreducible
  obtain ⟨Q₀, hQm, hQc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 D.host.E) (Ideal.span {(p : ℤ)})
    (by
      intro x hx
      have : x = 0 := (algebraMap ℤ (𝓞 D.host.E)).injective_int (by rw [RingHom.mem_ker] at hx; rw [hx, map_zero])
      rw [this]; exact Submodule.zero_mem _)
  have hunder : ∀ P : Ideal (𝓞 D.host.E), P.IsPrime → ((p : ℕ) : 𝓞 D.host.E) ∈ P →
      P.under ℤ = Ideal.span {(p : ℤ)} := by
    intro P hP hpP
    refine (hPmax.eq_of_le ?_ ?_).symm
    · intro h
      have h1 : (1 : ℤ) ∈ P.under ℤ := by rw [h]; trivial
      rw [Ideal.under_def, Ideal.mem_comap, map_one] at h1
      exact hP.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.under_def, Ideal.mem_comap]
      simpa using hpP
  have hpQ : ((p : ℕ) : 𝓞 D.host.E) ∈ Q₀ := by
    have : (p : ℤ) ∈ Q₀.comap (algebraMap ℤ (𝓞 D.host.E)) := by rw [hQc]; exact Ideal.mem_span_singleton_self _
    rw [Ideal.mem_comap] at this
    simpa using this
  have hQ0 : Q₀ ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hpQ
    exact hp.out.ne_zero (by exact_mod_cast hpQ)
  have hQfin : Finite (𝓞 D.host.E ⧸ Q₀) := Ideal.finiteQuotientOfFreeOfNeBot Q₀ hQ0
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ G Q₀
  have hstab : σ • Q₀ = Q₀ := MulAction.mem_stabilizer_iff.mp hσ.mem_stabilizer

  have hfix : ∀ P : Ideal (𝓞 D.host.E), P.IsPrime → ((p : ℕ) : 𝓞 D.host.E) ∈ P → σ • P = P := by
    intro P hP hpP
    have hu : Q₀.under ℤ = P.under ℤ := by
      rw [hunder P hP hpP, hunder Q₀ hQm.isPrime hpQ]
    obtain ⟨τ, hτ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq ℤ (𝓞 D.host.E) G Q₀ P hu
    rw [hτ, smul_smul, hcomm, ← smul_smul, hstab]

  let τ' : D.host.E ≃ₐ[ℚ] D.host.E := (galRestrict ℤ ℚ D.host.E (𝓞 D.host.E)).symm σ
  let g : D.R.GG := D.host.gal τ'
  have hsg : D.host.sigmaOf g = τ' := by
    change (D.host.gal).symm (D.host.gal τ') = τ'
    exact MulEquiv.symm_apply_apply _ _
  have hfun : ∀ x : 𝓞 D.host.E,
      RingOfIntegers.mapRingEquiv (D.host.sigmaOf g : D.host.E ≃+* D.host.E) x = σ • x := by
    intro x
    apply RingOfIntegers.ext
    rw [RingOfIntegers.mapRingEquiv_apply]
    have h1 : σ = galRestrict ℤ ℚ D.host.E (𝓞 D.host.E) τ' := (MulEquiv.apply_symm_apply _ σ).symm
    have h2 := algebraMap_galRestrict_apply (A := ℤ) (K := ℚ) (L := D.host.E) (B := 𝓞 D.host.E) τ' x
    rw [← h1] at h2
    change (D.host.sigmaOf g) (x : D.host.E) = algebraMap (𝓞 D.host.E) D.host.E (σ x)
    rw [h2, hsg]
  refine ⟨g, ?_, ?_⟩
  ·
    intro hgPsi
    have hbK : D.host.sqrtMinusD ∈ D.host.K := IntermediateField.mem_adjoin_simple_self ℚ _
    have hb := Formalism.MainNotions.UnusedSlot33.HK.sigmaOf_fix_K D.host g hgPsi _ hbK
    have hbsq : D.host.sqrtMinusD ^ 2 = -((D.host.d : ℕ) : D.host.E) := D.host.sqrtMinusD_sq
    have hint : IsIntegral ℤ D.host.sqrtMinusD := by
      refine IsIntegral.of_pow (n := 2) (by norm_num) ?_
      rw [hbsq]
      have : -((D.host.d : ℕ) : D.host.E) = algebraMap ℤ D.host.E (-(D.host.d : ℤ)) := by push_cast; rfl
      rw [this]
      exact isIntegral_algebraMap
    let β : 𝓞 D.host.E := ⟨D.host.sqrtMinusD, hint⟩
    have hβsq : β ^ 2 = ((-(D.host.d : ℤ) : ℤ) : 𝓞 D.host.E) := by
      apply RingOfIntegers.ext
      push_cast
      exact hbsq
    have hσβ : σ • β = β := by
      rw [← hfun]
      apply RingOfIntegers.ext
      rw [RingOfIntegers.mapRingEquiv_apply]
      exact hb

    have hcard : Nat.card (ℤ ⧸ Q₀.under ℤ) = p := by
      rw [hunder Q₀ hQm.isPrime hpQ, Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]
    have hfr := hσ β
    rw [hcard] at hfr
    change σ • β - β ^ p ∈ Q₀ at hfr
    rw [hσβ] at hfr

    have hl : legendreSym p (-(D.host.d : ℤ)) = -1 := by rw [jacobiSym.legendreSym.to_jacobiSym]; exact hI
    have he := legendreSym.eq_pow p (-(D.host.d : ℤ))
    rw [hl] at he
    obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (-1) ((-(D.host.d : ℤ)) ^ (p / 2)) p).mp (by push_cast at he ⊢; exact he)
    have hodd : p = 2 * (p / 2) + 1 := by
      rcases hp.out.eq_two_or_odd' with h | h
      · exact absurd h hp2
      · obtain ⟨k, hk⟩ := h; omega
    have hβp : β ^ p = β * (((-(D.host.d : ℤ)) ^ (p / 2) : ℤ) : 𝓞 D.host.E) := by
      conv_lhs => rw [hodd]
      rw [pow_succ, pow_mul, hβsq, mul_comm]
      push_cast
      ring
    have h2β : 2 * β ∈ Q₀ := by
      have e1 : ((-(D.host.d : ℤ)) ^ (p / 2) : ℤ) = -1 + p * t := by linarith
      rw [hβp, e1] at hfr
      have e2 : 2 * β = (β - β * (((-1 + p * t : ℤ)) : 𝓞 D.host.E)) + ((p : ℕ) : 𝓞 D.host.E) * ((t : 𝓞 D.host.E) * β) := by
        push_cast; ring
      rw [e2]
      exact Q₀.add_mem hfr (Q₀.mul_mem_right _ hpQ)
    have h4d : (((-4 * (D.host.d : ℤ)) : ℤ) : 𝓞 D.host.E) ∈ Q₀ := by
      have : (((-4 * (D.host.d : ℤ)) : ℤ) : 𝓞 D.host.E) = (2 * β) * (2 * β) := by
        rw [show (2 * β) * (2 * β) = 4 * β ^ 2 by ring, hβsq]; push_cast; ring
      rw [this]; exact Q₀.mul_mem_right _ h2β
    have hdvd : (p : ℤ) ∣ -4 * (D.host.d : ℤ) := by
      have : (-4 * (D.host.d : ℤ)) ∈ Q₀.comap (algebraMap ℤ (𝓞 D.host.E)) := by
        rw [Ideal.mem_comap]; simpa using h4d
      rw [hQc, Ideal.mem_span_singleton] at this
      exact this
    rw [neg_mul, dvd_neg] at hdvd
    rcases hpZ.dvd_or_dvd hdvd with h4 | hd
    · have : (p : ℤ) ∣ 2 * 2 := by norm_num at h4 ⊢; exact h4
      rcases hpZ.dvd_or_dvd this with h2 | h2 <;>
      · have h2' : p ∣ 2 := by exact_mod_cast h2
        rcases (Nat.prime_two.eq_one_or_self_of_dvd p h2') with h | h
        · exact hp.out.one_lt.ne' h
        · exact hp2 h
    · have h0 : ((-(D.host.d : ℤ) : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ((dvd_neg).mpr hd)
      have := (legendreSym.eq_zero_iff p (-(D.host.d : ℤ))).mpr h0
      rw [hl] at this
      norm_num at this
  ·
    intro P hP hP0 hpP
    have hσP := hfix P hP hpP
    ext y
    rw [Ideal.mem_map_of_equiv]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hfun]
      have := Ideal.smul_mem_pointwise_smul σ x P hx
      rwa [hσP] at this
    · intro hy
      refine ⟨σ⁻¹ • y, ?_, ?_⟩
      · rw [← hσP] at hy
        have : σ • (σ⁻¹ • y) ∈ σ • P := by rwa [smul_inv_smul]
        exact (Ideal.smul_mem_pointwise_smul_iff).mp this
      · rw [hfun, smul_inv_smul]
end GlobalTheory.NormUnitInert
