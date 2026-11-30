-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.frobpin_sK_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:55:54.03568+00:00
-- url     : https://prove2.me/submissions/b14a6c68-3945-4a58-9492-baaf371a34b0

import Definitions.hex_4e.hex_75.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantUniformizer
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_37.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrobPiNPf
import Theorems.hex_a7.hex_39.Thm_Formalism_MainNotions_N_Ln34_max_unramified_finrank_pos
import Theorems.hex_8a.hex_f2.Thm_Formalism_MainNotions_N_Ln34_frobpin_finrank_sup
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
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
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
theorem _root_.solution {l : ℕ} [Fact l.Prime] (hl : l ≠ 2) (K LL : FinExt l) (hG : Good K 1 LL) :
    1 ≤ sK l K := by
  have hlp : l.Prime := Fact.out
  have hl3 : 2 ≤ l - 1 := by
    have := hlp.two_le
    omega
  have hl0 : (l : Om l) ≠ 0 := by
    have h : (l : Om l) = algebraMap ℚ_[l] (Om l) (l : ℚ_[l]) := (map_natCast _ _).symm
    rw [h]
    exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hlp.ne_zero)
  have : NeZero (l : Om l) := ⟨hl0⟩
  have hdeg : (Polynomial.cyclotomic l (Om l)).degree ≠ 0 := by
    rw [Polynomial.degree_cyclotomic, Nat.totient_prime hlp]
    exact_mod_cast (by omega : l - 1 ≠ 0)
  obtain ⟨z, hz0⟩ := IsAlgClosed.exists_root _ hdeg
  have hz : IsPrimitiveRoot z l := Polynomial.isRoot_cyclotomic_iff.1 hz0
  have hKs : Ks K 1 = K0 K ⊔ IntermediateField.adjoin ℚ_[l] {z} := by
    unfold Ks
    congr 1
    apply le_antisymm
    · refine IntermediateField.adjoin_le_iff.2 fun x hx => ?_
      have hx' : x ^ l = 1 := by simpa using hx
      obtain ⟨i, -, rfl⟩ := hz.eq_pow_of_pow_eq_one hx'
      exact pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _
    · refine IntermediateField.adjoin.mono _ _ _ ?_
      intro x hx
      rw [Set.mem_singleton_iff.1 hx]
      show z ^ l ^ 1 = 1
      rw [pow_one]
      exact hz.pow_eq_one
  have hint : IsIntegral (K0 K) z := by
    have h1 : IsIntegral ℚ_[l] z :=
      ⟨Polynomial.X ^ l - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 hlp.ne_zero,
        by simp [hz.pow_eq_one]⟩
    exact h1.tower_top
  have hfin : finrank ℚ_[l] ↥(Ks K 1) = finrank ℚ_[l] ↥(K0 K) * (minpoly (K0 K) z).natDegree := by
    rw [hKs]
    exact frobpin_finrank_sup (K0 K) z hint
  have hmin : (minpoly (K0 K) z).natDegree ≤ l - 1 := by
    have hroot : Polynomial.aeval z (Polynomial.cyclotomic l (K0 K)) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
      exact hz0
    have hdvd := minpoly.dvd (K0 K) z hroot
    rw [← Nat.totient_prime hlp, ← Polynomial.natDegree_cyclotomic l (K0 K)]
    exact Polynomial.natDegree_le_of_dvd hdvd (Polynomial.cyclotomic_ne_zero _ _)
  have hf := max_unramified_finrank_pos K
  have ht := Module.finrank_mul_finrank ℚ_[l] ↥(K0 K) ↥K.1
  have hKle : K.1 ≤ Ks K 1 := hG.2.2.1
  have hpos : 0 < finrank ℚ_[l] ↥(Ks K 1) := by
    rw [hfin]
    exact Nat.mul_pos hf (minpoly.natDegree_pos hint)
  have hfd : FiniteDimensional ℚ_[l] ↥(Ks K 1) := Module.finite_of_finrank_pos hpos
  have hle : finrank ℚ_[l] ↥K.1 ≤ finrank ℚ_[l] ↥(Ks K 1) :=
    LinearMap.finrank_le_finrank_of_injective (f := (IntermediateField.inclusion hKle).toLinearMap)
      (IntermediateField.inclusion hKle).injective
  have he : eK K ≤ l - 1 := by
    have h2 : finrank ℚ_[l] ↥(K0 K) * eK K ≤ finrank ℚ_[l] ↥(K0 K) * (l - 1) := by
      rw [ht]
      exact hle.trans (hfin ▸ Nat.mul_le_mul_left _ hmin)
    exact Nat.le_of_mul_le_mul_left h2 hf
  have hepos : 0 < eK K := by
    have hK : 0 < finrank ℚ_[l] ↥K.1 := by
      have := K.2
      exact Module.finrank_pos
    rw [← ht] at hK
    have h3 : 0 < finrank ↥(K0 K) ↥K.1 :=
      Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hK; exact lt_irrefl 0 hK)
    exact h3
  exact Nat.div_pos he hepos
end Formalism.MainNotions.N.Ln34
