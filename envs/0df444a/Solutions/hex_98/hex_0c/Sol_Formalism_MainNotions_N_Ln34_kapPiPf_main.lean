-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.kapPiPf_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:08:13.383925+00:00
-- url     : https://prove2.me/submissions/c593fc0c-dacf-4867-8f09-26c9021e01a2

import Definitions.hex_2e.hex_ab.Def_Formalism_SharpRestriction_LevelLetterCocycles_FirstFrameStepImplication
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_bc.hex_6d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_SumIocPadicValNatAddFactorial
import Definitions.hex_a9.hex_29.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_KapPiPf
import Theorems.hex_b6.hex_50.Thm_Formalism_MainNotions_N_Ln34_kapPiPf_sum
import Theorems.hex_56.hex_15.Thm_Formalism_MainNotions_N_Ln34_kapPiPf_card
import Theorems.hex_d8.hex_46.Thm_Formalism_MainNotions_N_Ln34_kapPiPf_uU
import Theorems.hex_a9.hex_5f.Thm_DualFramesAlt_Val_emult_of_valuation_one
import Theorems.hex_69.hex_66.Thm_DualFramesAlt_Val_emult_zpow_sub_one
import Theorems.hex_ac.hex_7d.Thm_DualFramesAlt_Val_p_dvd_of_valuation_one
import Theorems.hex_49.hex_da.Thm_DualFramesAlt_Val_val_prod_one_sub_zpow
import Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key
import Theorems.hex_8e.hex_24.Thm_Formalism_CL_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_f3.hex_de.Thm_Formalism_ZetaNonvanishing_EisensteinCokernelLengthsFacts_FactorialValuationBoundsFacts_key
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution {l : ℕ} [Fact l.Prime] (hl : l ≠ 2) (P : LocPrime l) (H : LocHW l P)
    (K LL : FinExt l) (hg : Good K 1 LL) (h' S : ℕ) (up : (↥K.1 →ₐ[ℚ_[l]] ↥LL.1) → Bool)
    (b : (↥K.1 →ₐ[ℚ_[l]] ↥LL.1) → ℕ) (c : ZMod (finrank ℚ_[l] ↥(K0 K)))
    (hb : ∀ τ, 0 < b τ) (hbh : ∀ τ, b τ + S ≤ h') :
    KapPi (H.W K 1 LL hg) c S h' (kapA l (eK K) h' S) up b := by
  obtain ⟨χ, hv1, hv0, hpow⟩ := kapPiPf_uU P H K LL hg
  have : FiniteDimensional ℚ_[l] ↥K.1 := K.2
  have : FiniteDimensional ↥(K0 K) ↥K.1 := FiniteDimensional.right ℚ_[l] ↥(K0 K) ↥K.1
  haveI : Fintype {τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1 // Formalism.MainNotions.DeltaInvariantLattices.OverLetter (H.W K 1 LL hg) τ c} :=
    Fintype.ofFinite _
  have hΩ : ∀ i ∈ OmF (H.W K 1 LL hg) c S h' up b,
      ∃ τ : {τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1 // Formalism.MainNotions.DeltaInvariantLattices.OverLetter (H.W K 1 LL hg) τ c},
        (up τ.1 = true ∧ -((b τ.1 : ℤ) + S) ≤ i ∧ i < -(b τ.1 : ℤ)) ∨
        (up τ.1 = false ∧ (b τ.1 : ℤ) ≤ i ∧ i < b τ.1 + S) := by
    intro i hi
    unfold OmF at hi
    simp only [Finset.mem_filter] at hi
    obtain ⟨-, τ, hτ, h⟩ := hi
    exact ⟨⟨τ, hτ⟩, h⟩
  have h0 : (0 : ℤ) ∉ OmF (H.W K 1 LL hg) c S h' up b := by
    intro hi
    obtain ⟨τ, h⟩ := hΩ 0 hi
    have := hb τ.1
    omega
  have hsum := kapPiPf_sum
    (ι := {τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1 // Formalism.MainNotions.DeltaInvariantLattices.OverLetter (H.W K 1 LL hg) τ c}) l (fun τ => up τ.1) (fun τ => b τ.1) S h' (fun τ => hb τ.1)
    (fun τ => hbh τ.1) _ hΩ
  have hcard : Fintype.card
      {τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1 // Formalism.MainNotions.DeltaInvariantLattices.OverLetter (H.W K 1 LL hg) τ c} ≤ eK K := by
    rw [Fintype.card_eq_nat_card]
    exact kapPiPf_card (H.W K 1 LL hg) c
  obtain ⟨X, hXd⟩ : ∃ X : ℤ_[l],
      ∏ i ∈ OmF (H.W K 1 LL hg) c S h' up b, (1 - ((χ ^ i : ℤ_[l]ˣ) : ℤ_[l])) = X := ⟨_, rfl⟩
  have hXval : X.valuation = ∑ i ∈ OmF (H.W K 1 LL hg) c S h' up b, (1 + padicValNat l i.natAbs) := by
    rw [← hXd]
    exact DualFramesAlt.Val.val_prod_one_sub_zpow hl χ hv1 hv0 _ h0
  have hX0 : X ≠ 0 := by
    rw [← hXd, Finset.prod_ne_zero_iff]
    intro i hi h
    have hi0 : i ≠ 0 := fun h2 => h0 (h2 ▸ hi)
    have he := DualFramesAlt.Val.emult_zpow_sub_one hl χ (DualFramesAlt.Val.p_dvd_of_valuation_one hv0 hv1)
      (DualFramesAlt.Val.emult_of_valuation_one hv0 hv1) hi0
    rw [sub_eq_zero.2 (sub_eq_zero.1 h).symm, emultiplicity_zero] at he
    exact ENat.top_ne_natCast _ he
  obtain ⟨V, hV⟩ : ∃ V : ℕ, X.valuation = V := ⟨_, rfl⟩
  have hVκ : V ≤ kapA l (eK K) h' S := by
    rw [← hV, hXval]
    unfold kapA
    exact hsum.trans (Nat.mul_le_mul_right _ hcard)
  obtain ⟨w, hw⟩ : ∃ w : ℤ_[l]ˣ, X = (w : ℤ_[l]) * (l : ℤ_[l]) ^ V :=
    ⟨_, by rw [← hV]; exact PadicInt.unitCoeff_spec hX0⟩
  have key : (w⁻¹ : ℤ_[l]ˣ) * (l : ℤ_[l]) ^ (kapA l (eK K) h' S - V) * X =
      (l : ℤ_[l]) ^ kapA l (eK K) h' S := by
    conv_lhs => rw [hw]
    rw [show (w⁻¹ : ℤ_[l]ˣ) * (l : ℤ_[l]) ^ (kapA l (eK K) h' S - V) *
        (((w : ℤ_[l]ˣ) : ℤ_[l]) * (l : ℤ_[l]) ^ V) =
        (((w⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) * ((w : ℤ_[l]ˣ) : ℤ_[l])) *
        ((l : ℤ_[l]) ^ (kapA l (eK K) h' S - V) * (l : ℤ_[l]) ^ V) by ring,
      Units.inv_mul, one_mul, ← pow_add, Nat.sub_add_cancel hVκ]
  have hpi : piOm1 (H.W K 1 LL hg) c S h' up b = algebraMap ℤ_[l] ↥(OL LL) X := by
    unfold piOm1
    rw [← hXd, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_sub, map_one, hpow i]
  refine ⟨algebraMap ℤ_[l] ↥(OL LL)
    (((w⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) * (l : ℤ_[l]) ^ (kapA l (eK K) h' S - V)), ?_⟩
  rw [hpi, ← map_mul, key, map_pow, map_natCast, P.PD_p K]
end Formalism.MainNotions.N.Ln34
