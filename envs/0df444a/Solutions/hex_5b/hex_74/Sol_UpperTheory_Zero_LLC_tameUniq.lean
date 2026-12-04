-- Prove2me | solution 1 for UpperTheory.Zero.LLC.tameUniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:50:21.485136+00:00
-- url     : https://prove2.me/submissions/efbce978-8ef3-41a5-b74e-083c8dec6d9c

import Definitions.hex_72.hex_39.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_RecTTransport
import Definitions.hex_32.hex_be.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_EquivariantPartsOfFiniteType
import Definitions.hex_a1.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_PairingFactorsThroughPeriods
import Definitions.hex_0c.hex_29.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_MemOfTameGeneratorFrobenius
import Definitions.hex_95.hex_8b.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_IsUnitRho
import Definitions.hex_28.hex_46.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_TameUniq
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_4c.hex_7e.Thm_GlobalTheory_HeckeGal_IsLAdicOf_frob
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_78.hex_97.Thm_GlobalTheory_MemTame_exists_tameGenAt
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_da.hex_e5.Thm_GlobalTheory_TameInertiaGen_exists_tameGenAt
import Theorems.hex_63.hex_13.Thm_GlobalTheory_WeilDeligne_WD_inePol_of_mem_Ine
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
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
import Theorems.hex_ce.hex_2d.Thm_PositivityTheory_Rg_DzCount_DepthZeroEigenvalues_eig_prod
import Theorems.hex_ab.hex_f3.Thm_PositivityTheory_Rg_DzCount_DepthZeroEigenvalues_exists_good
import Theorems.hex_99.hex_2f.Thm_PositivityTheory_Rg_DzCount_DepthZeroEigenvalues_isUnit_rho
import Theorems.hex_8b.hex_3f.Thm_PositivityTheory_Rg_DzCount_TameWeilRepresentationIrreducibility_irreducible_monodromy_zero
import Theorems.hex_48.hex_21.Thm_PositivityTheory_Rg_DzCount_TameWeilRepresentationIrreducibility_irreducible_nontrivial
import Theorems.hex_ed.hex_3a.Thm_PositivityTheory_Rg_DzCount_TameWeilRepresentationIrreducibility_irreducible_stable_bot_or_top
import Theorems.hex_54.hex_31.Thm_PositivityTheory_Rg_DzCount_TameWeilRepresentationIrreducibility_mem_of_injective_maps_into
import Theorems.hex_aa.hex_11.Thm_PositivityTheory_Rg_DzCount_TameWeilRepresentationIrreducibility_mem_of_tame_generator_frobenius
import Theorems.hex_e0.hex_ee.Thm_PositivityTheory_Rg_DzCount_TameWeilRepresentationIrreducibility_mem_weil_intertwining_iff
import Theorems.hex_08.hex_f4.Thm_PositivityTheory_Rg_DzCount_TameWeilRepresentationIrreducibility_mem_weil_stabiliser_iff
import Theorems.hex_5e.hex_ad.Thm_PositivityTheory_Rg_DzCount_TameWeilRepresentationIrreducibility_wild_inertia_isWild
import Theorems.hex_54.hex_b9.Thm_PositivityTheory_Rg_DzCount_st1a
import Theorems.hex_fa.hex_39.Thm_PositivityTheory_Rg_DzCount_st1b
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv


section
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil
open PositivityTheory.Rg.DzCount
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.Zero.LLC
section Fields
variable {g n : ℕ} [Fact g.Prime] {K : Type} [Field K] [Algebra (ZMod g) K]
private theorem pow_period (hn : 0 < n) (hr : Module.finrank (ZMod g) K = n) (z : Kˣ) :
    z ^ g ^ n = z := by
  have h1 : Module.Finite (ZMod g) K := Module.finite_of_finrank_pos (hr ▸ hn)
  have h2 : Finite K := Module.finite_of_finite (ZMod g)
  have h3 : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K = g ^ n := by
    rw [Module.card_eq_pow_finrank (K := ZMod g) (V := K), ZMod.card, hr]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, ← hc, FiniteField.pow_card]
private theorem prod_shift {M : Type*} [CommMonoid M] {n : ℕ} (hn : 0 < n) (f : ℕ → M)
    (hf : ∀ i, f (i + n) = f i) (j : ℕ) :
    ∏ i ∈ Finset.range n, f (i + j) = ∏ i ∈ Finset.range n, f i := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [← ih, Finset.prod_range_succ (fun i => f (i + (j + 1))),
      Finset.prod_range_succ' (fun i => f (i + j))]
    have e1 : f (m + (j + 1)) = f (0 + j) := by
      have := hf j
      rw [show j + (m + 1) = m + (j + 1) by omega] at this
      simpa using this
    rw [e1]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    omega
private theorem orbit_of_sums (hn : 0 < n) (θ θ' : Kˣ →* ℂˣ)
    (h : ∀ z : Kˣ, ∑ i ∈ Finset.range n, ((θ (z ^ g ^ i) : ℂˣ) : ℂ) =
      ∑ i ∈ Finset.range n, ((θ' (z ^ g ^ i) : ℂˣ) : ℂ)) :
    ∃ j < n, θ' = θ ^ g ^ j := by
  classical
  let v : (Kˣ →* ℂˣ) → (Kˣ → ℂ) := fun χ x => ((χ x : ℂˣ) : ℂ)
  have hv : LinearIndependent ℂ v := by
    have hinj : Function.Injective (fun χ : Kˣ →* ℂˣ => (Units.coeHom ℂ).comp χ) := by
      intro χ χ' e
      ext x
      exact congrArg (fun f : Kˣ →* ℂ => f x) e
    have h0 := (linearIndependent_monoidHom Kˣ ℂ).comp _ hinj
    exact h0
  by_contra hne
  push_neg at hne
  let l1 : (Kˣ →* ℂˣ) →₀ ℂ := ∑ i ∈ Finset.range n, Finsupp.single (θ ^ g ^ i) 1
  let l2 : (Kˣ →* ℂˣ) →₀ ℂ := ∑ i ∈ Finset.range n, Finsupp.single (θ' ^ g ^ i) 1
  have hl : Finsupp.linearCombination ℂ v l1 = Finsupp.linearCombination ℂ v l2 := by
    simp only [l1, l2, map_sum, Finsupp.linearCombination_single, one_smul]
    funext z
    simp only [Finset.sum_apply, v, MonoidHom.pow_apply, Units.val_pow_eq_pow_val]
    have := h z
    simpa only [map_pow, Units.val_pow_eq_pow_val] using this
  have he : l1 = l2 := hv.finsuppLinearCombination_injective hl
  have h1 : l1 θ' = 0 := by
    simp only [l1, Finsupp.finset_sum_apply, Finsupp.single_apply]
    exact Finset.sum_eq_zero fun i hi => if_neg fun e => hne i (Finset.mem_range.mp hi) e.symm
  have h2 : l2 θ' ≠ 0 := by
    simp only [l2, Finsupp.finset_sum_apply, Finsupp.single_apply]
    rw [Finset.sum_boole]
    have : (Finset.filter (fun i => θ' ^ g ^ i = θ') (Finset.range n)).card ≠ 0 := by
      refine Finset.card_ne_zero.mpr ⟨0, ?_⟩
      simp [hn]
    exact_mod_cast this
  exact h2 (he ▸ h1)
end Fields
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
open TameWeilRepresentationIrreducibility in

private theorem pair_of_gen (φ : Weil h) (hφ : deg φ = -1) : ∃ t₀ : Ine (F := E) A,
    (∀ (n : ℕ) (a : WDRep h (Fin n → ℂ)), (∀ σ : Weil h, Formalism.MainNotions.BlochKatoReduction.IsWild A (σ : G E Ω) → a.ρ σ = 1) →
      a.ρ (ineIncl h t₀) * a.ρ φ = a.ρ φ * a.ρ (ineIncl h t₀) ^ normV w ∧
        (a.ρ.IsIrreducible → IrrPair (a.ρ (ineIncl h t₀)) (a.ρ φ))) ∧
    ∀ (n m : ℕ) (a : WDRep h (Fin n → ℂ)) (b : WDRep h (Fin m → ℂ)),
      (∀ σ : Weil h, Formalism.MainNotions.BlochKatoReduction.IsWild A (σ : G E Ω) → a.ρ σ = 1) →
      (∀ σ : Weil h, Formalism.MainNotions.BlochKatoReduction.IsWild A (σ : G E Ω) → b.ρ σ = 1) → a.ρ.IsIrreducible → b.ρ.IsIrreducible →
      ∀ e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin m → ℂ), (∀ v, e (a.ρ (ineIncl h t₀) v) = b.ρ (ineIncl h t₀) (e v)) →
        (∀ v, e (a.ρ φ v) = b.ρ φ (e v)) → a.Iso b := by
  obtain ⟨γ0, hγ⟩ := GlobalTheory.MemTame.exists_tameGenAt E Ω w A h
  have e0 : ineIncl h (⟨γ0, hγ.1⟩ : Ine (F := E) A) = (⟨γ0, Ine_le_Weil h hγ.1⟩ : Weil h) :=
    Subtype.ext rfl
  refine ⟨⟨γ0, hγ.1⟩, ?_, ?_⟩
  · rw [e0]
    intro n a ha
    have hT : a.Tame := fun σ hσ => ha σ (wild_inertia_isWild hσ)
    refine ⟨?_, fun hirr => ?_⟩
    · have hF : deg φ⁻¹ = 1 := by simp [hφ]
      have h1 := hT.conj_eq_pow (γ := ⟨γ0, Ine_le_Weil h hγ.1⟩) (φ := φ⁻¹) hγ.1 hF
      rw [← h1, ← map_mul, ← map_mul]
      congr 1
      group
    · have := irreducible_nontrivial hirr
      refine ⟨inferInstance, fun U hM hG => ?_⟩
      have hinj : ∀ σ, Function.Injective (a.ρ σ) := fun σ =>
        (Representation.apply_bijective a.ρ σ).1
      have hall : ∀ σ, σ ∈ weilStabiliserSubgroup a.ρ U :=
        mem_of_tame_generator_frobenius a.ρ a.smooth (fun σ hσ => ha σ (wild_inertia_isWild hσ)) hγ hφ (weilStabiliserSubgroup a.ρ U)
          (fun σ hσ => mem_weil_stabiliser_iff.mpr fun v => by rw [hσ, Module.End.one_apply])
          (mem_weil_stabiliser_iff.mpr fun v => ⟨hM v, fun hv => mem_of_injective_maps_into (hinj _) hM hv⟩)
          (mem_weil_stabiliser_iff.mpr fun v => ⟨hG v, fun hv => mem_of_injective_maps_into (hinj _) hG hv⟩)
      exact irreducible_stable_bot_or_top hirr U (fun σ v hv => (mem_weil_stabiliser_iff.mp (hall σ) v).mp hv)
  · rw [e0]
    intro n m a b ha hb hirra hirrb e hγe hφe
    have hNa := irreducible_monodromy_zero a hirra
    have hNb := irreducible_monodromy_zero b hirrb
    let f : Weil h →* Module.End ℂ (Fin n → ℂ) × Module.End ℂ (Fin m → ℂ) := MonoidHom.prod a.ρ b.ρ
    have hf : IsSmooth f := IsSmooth.of_le₂ a.smooth b.smooth (fun σ h1 h2 => Prod.ext h1 h2)
    have hall : ∀ σ, σ ∈ weilIntertwiningSubgroup a.ρ b.ρ e :=
      mem_of_tame_generator_frobenius f hf
        (fun σ hσ => Prod.ext (ha σ (wild_inertia_isWild hσ)) (hb σ (wild_inertia_isWild hσ)))
        hγ hφ (weilIntertwiningSubgroup a.ρ b.ρ e)
        (fun σ hσ => mem_weil_intertwining_iff.mpr fun v => by
          have h1 : a.ρ σ = 1 := congrArg Prod.fst hσ
          have h2 : b.ρ σ = 1 := congrArg Prod.snd hσ
          rw [h1, h2, Module.End.one_apply, Module.End.one_apply])
        (mem_weil_intertwining_iff.mpr hγe) (mem_weil_intertwining_iff.mpr hφe)
    show ∃ e' : (Fin n → ℂ) ≃ₗ[ℂ] (Fin m → ℂ), (∀ σ v, e' (a.ρ σ v) = b.ρ σ (e' v)) ∧ ∀ v, e' (a.N v) = b.N (e' v)
    exact ⟨e, fun σ v => mem_weil_intertwining_iff.mp (hall σ) v, fun v => by rw [hNa, hNb]; simp⟩
private theorem charpoly_of_inFor {g n m : ℕ} {K : Type} [Field K] {R : Ine (F := E) A →* Kˣ}
    {θ : Kˣ →* ℂˣ} (a : WDRep h (Fin m → ℂ)) (hV : InFor g n R θ (WD.mk a)) (t : Ine (F := E) A) :
    (a.ρ (ineIncl h t)).charpoly = ∏ j ∈ Finset.range n, (X - C ((θ (R t ^ g ^ j) : ℂˣ) : ℂ)) := by
  have := hV t
  rwa [WD.inePol_of_mem_Ine _ t.2, WD.charPol_mk] at this
private theorem eigenvalue_iff {g n m : ℕ} {K : Type} [Field K] {R : Ine (F := E) A →* Kˣ}
    {θ : Kˣ →* ℂˣ} (a : WDRep h (Fin m → ℂ)) (hV : InFor g n R θ (WD.mk a)) (t : Ine (F := E) A)
    (z : ℂ) : Module.End.HasEigenvalue (a.ρ (ineIncl h t)) z ↔
      ∃ i < n, z = ((θ (R t ^ g ^ i) : ℂˣ) : ℂ) := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, charpoly_of_inFor a hV t, IsRoot.def,
    eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]
end UpperTheory.Zero.LLC
end
end

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil
open PositivityTheory.Rg.DzCount
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory.Zero.LLC
namespace UpperTheory.Zero.LLC
theorem _root_.solution :
    UpperTheory.Zero.LLC.TameUniq := by
  intro E Ω _ _ _ _ _ A w h g _ n K _ _ R hR θ hθ V hV
  have hn := hR.pos
  have hr := hR.rank
  refine ⟨fun j => ?_, fun θ' hθ' => ?_, fun V' hi hi' ht ht' hV' hdet => ?_⟩
  · intro t
    rw [hV t]
    have hf : ∀ i, (X - C ((θ (R t ^ g ^ (i + n)) : ℂˣ) : ℂ) : ℂ[X]) =
        X - C ((θ (R t ^ g ^ i) : ℂˣ) : ℂ) := by
      intro i
      have e : R t ^ g ^ (i + n) = R t ^ g ^ i := by
        rw [add_comm, pow_add, mul_comm, pow_mul, pow_period hn hr]
      rw [e]
    rw [← prod_shift hn (fun i => (X - C ((θ (R t ^ g ^ i) : ℂˣ) : ℂ) : ℂ[X])) hf j]
    refine Finset.prod_congr rfl fun i _ => ?_
    have e : (θ ^ g ^ j) (R t ^ g ^ i) = θ (R t ^ g ^ (i + j)) := by
      rw [MonoidHom.pow_apply, ← map_pow, ← pow_mul, pow_add]
    rw [e]
  · refine orbit_of_sums hn θ θ' fun z => ?_
    obtain ⟨t, rfl⟩ := hR.surj z
    have e := congrArg Polynomial.nextCoeff ((hV t).symm.trans (hθ' t))
    rw [prod_X_sub_C_nextCoeff, prod_X_sub_C_nextCoeff] at e
    exact neg_injective e
  · obtain ⟨φ, hφ⟩ : ∃ φ : Weil h, deg φ = -1 := ⟨(frob h)⁻¹, by simp [deg_frob]⟩
    obtain ⟨t₀, h1, h2⟩ := pair_of_gen φ hφ
    obtain ⟨m, a, rfl, hai, hat⟩ := PositivityTheory.Rg.DzCount.DepthZeroEigenvalues.exists_good hi ht
    obtain ⟨m', a', rfl, hai', hat'⟩ := PositivityTheory.Rg.DzCount.DepthZeroEigenvalues.exists_good hi' ht'
    have hdim : ∀ {m : ℕ} (b : WDRep h (Fin m → ℂ)), InFor g n R θ (WD.mk b) →
        Module.finrank ℂ (Fin m → ℂ) = n := by
      intro m b hb
      have e := congrArg Polynomial.natDegree (charpoly_of_inFor b hb t₀)
      rwa [LinearMap.charpoly_natDegree, natDegree_finset_prod_X_sub_C_eq_card, Finset.card_range] at e
    have hm := hdim a hV
    have hm' := hdim a' hV'
    obtain ⟨hc, hirr⟩ := h1 m a hat
    obtain ⟨hc', -⟩ := h1 m' a' hat'
    rw [hR.normV_eq] at hc hc'
    obtain ⟨z, hz1, hz2⟩ := st1a (Fin m → ℂ) g (a.ρ (ineIncl h t₀)) (a.ρ φ)
      (PositivityTheory.Rg.DzCount.DepthZeroEigenvalues.isUnit_rho a _) (PositivityTheory.Rg.DzCount.DepthZeroEigenvalues.isUnit_rho a _) hc
      (hirr hai)
    rw [hm] at hz2
    obtain ⟨i, hin, hzi⟩ := (eigenvalue_iff a hV t₀ z).mp hz1
    have hz3 : Module.End.HasEigenvalue (a'.ρ (ineIncl h t₀)) (z ^ g ^ (n - i)) := by
      refine (eigenvalue_iff a' hV' t₀ _).mpr ⟨0, hn, ?_⟩
      rw [hzi, ← Units.val_pow_eq_pow_val, ← map_pow, ← pow_mul, ← pow_add,
        Nat.add_sub_of_le hin.le, pow_period hn hr]
      simp
    have hd : LinearMap.det (a.ρ φ) = LinearMap.det (a'.ρ φ) := by
      rw [← PositivityTheory.Rg.DzCount.DepthZeroEigenvalues.eig_prod, ← PositivityTheory.Rg.DzCount.DepthZeroEigenvalues.eig_prod]
      exact hdet φ
    obtain ⟨e, he1, he2⟩ := st1b (Fin m → ℂ) (Fin m' → ℂ) g n (n - i) _ (a.ρ φ) _ (a'.ρ φ) z hn hm hm'
      (PositivityTheory.Rg.DzCount.DepthZeroEigenvalues.isUnit_rho a _) (PositivityTheory.Rg.DzCount.DepthZeroEigenvalues.isUnit_rho a' _) hc hc' hz2 hz1 hz3 hd
    exact (WD.mk_eq_mk.mpr (h2 m m' a a' hat hat' hai hai' e he1 he2)).symm
end UpperTheory.Zero.LLC
