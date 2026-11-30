-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.w_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:03:04.855759+00:00
-- url     : https://prove2.me/submissions/74d71e9e-6cec-49d1-a165-bebc2644abf3

import Definitions.hex_4e.hex_75.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantUniformizer
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_92.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfB
import Definitions.hex_37.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrobPiNPf
import Definitions.hex_1e.hex_f6.Def_Formalism_PadicSubsetSums_StableGradedCounts_ARCReuse
import Definitions.hex_d8.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_WLocal
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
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
theorem _root_.solution {R : Type*} [CommRing R] (c L : R) (hc : IsUnit c) (l : ℕ) [Fact l.Prime]
    (hP : ∀ N : ℕ, ∃ b : R, L ^ (N + padicValNat l N.factorial) =
      b * ∏ y ∈ Finset.Ico 1 (N + 1), (c ^ y - 1))
    (a k : ℕ) (hk : k < 2 * a) :
    (∏ m ∈ (Finset.range (2 * a)).erase k, (c ^ k - c ^ m)) ∣
      L ^ (2 * a - 1 + padicValNat l (2 * a - 1).factorial) := by
  have hsplit : (Finset.range (2 * a)).erase k = Finset.range k ∪ Finset.Ico (k + 1) (2 * a) := by
    ext m; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range k) (Finset.Ico (k + 1) (2 * a)) := by
    rw [Finset.disjoint_left]; intro m h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  have hA : ∏ m ∈ Finset.range k, (c ^ k - c ^ m) =
      (∏ m ∈ Finset.range k, c ^ m) * ∏ y ∈ Finset.Ico 1 (k + 1), (c ^ y - 1) := by
    have e1 : ∀ m ∈ Finset.range k, c ^ k - c ^ m = c ^ m * (c ^ (k - m) - 1) := by
      intro m hm
      have hm' := Finset.mem_range.1 hm
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hm'.le]
    rw [Finset.prod_congr rfl e1, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_Ico_eq_prod_range, show k + 1 - 1 = k by omega,
      ← Finset.prod_range_reflect (fun j => c ^ (1 + j) - 1) k]
    refine Finset.prod_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.1 hm
    show c ^ (k - m) - 1 = c ^ (1 + (k - 1 - m)) - 1
    rw [show 1 + (k - 1 - m) = k - m by omega]
  have hB : ∏ m ∈ Finset.Ico (k + 1) (2 * a), (c ^ k - c ^ m) =
      (∏ m ∈ Finset.Ico (k + 1) (2 * a), -(c ^ k)) *
        ∏ y ∈ Finset.Ico 1 (2 * a - 1 - k + 1), (c ^ y - 1) := by
    have e2 : ∀ m ∈ Finset.Ico (k + 1) (2 * a), c ^ k - c ^ m = -(c ^ k) * (c ^ (m - k) - 1) := by
      intro m hm
      have hm' := (Finset.mem_Ico.1 hm).1
      have e : c ^ m = c ^ k * c ^ (m - k) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      rw [e]; ring
    rw [Finset.prod_congr rfl e2, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_Ico_eq_prod_range, Finset.prod_Ico_eq_prod_range,
      show 2 * a - 1 - k + 1 - 1 = 2 * a - (k + 1) by omega]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [show k + 1 + j - k = 1 + j by omega]
  have hU₁ : IsUnit (∏ m ∈ Finset.range k, c ^ m) := by
    rw [Finset.prod_pow_eq_pow_sum]; exact hc.pow _
  have hU₂ : IsUnit (∏ m ∈ Finset.Ico (k + 1) (2 * a), -(c ^ k)) := by
    rw [Finset.prod_const]; exact (hc.pow k).neg.pow _
  obtain ⟨b₁, hb₁⟩ := hP k
  obtain ⟨b₂, hb₂⟩ := hP (2 * a - 1 - k)
  have h1 : (∏ m ∈ Finset.range k, c ^ m) * ∏ y ∈ Finset.Ico 1 (k + 1), (c ^ y - 1) ∣
      L ^ (k + padicValNat l k.factorial) :=
    hU₁.mul_left_dvd.2 (Dvd.intro_left _ hb₁.symm)
  have h2 : (∏ m ∈ Finset.Ico (k + 1) (2 * a), -(c ^ k)) *
      ∏ y ∈ Finset.Ico 1 (2 * a - 1 - k + 1), (c ^ y - 1) ∣
      L ^ (2 * a - 1 - k + padicValNat l (2 * a - 1 - k).factorial) :=
    hU₂.mul_left_dvd.2 (Dvd.intro_left _ hb₂.symm)
  have hv : padicValNat l k.factorial + padicValNat l (2 * a - 1 - k).factorial ≤
      padicValNat l (2 * a - 1).factorial := by
    have hkN : k ≤ 2 * a - 1 := by omega
    have hd := Nat.factorial_mul_factorial_dvd_factorial hkN
    rw [← padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
    exact (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).1 (dvd_trans pow_padicValNat_dvd hd)
  rw [hsplit, Finset.prod_union hdisj, hA, hB]
  refine dvd_trans ?_ (pow_dvd_pow L (show k + padicValNat l k.factorial +
    (2 * a - 1 - k + padicValNat l (2 * a - 1 - k).factorial) ≤
      2 * a - 1 + padicValNat l (2 * a - 1).factorial by omega))
  rw [pow_add]
  exact mul_dvd_mul h1 h2
end Formalism.MainNotions.N.Ln34
