-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.weight_of_canonical_Psi_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:52:58.605737+00:00
-- url     : https://prove2.me/submissions/524d3756-8c34-4ad4-a9ac-394eb3df23a8

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Theorems.hex_0d.hex_6a.Thm_P2M_Formalism_MainNotions_LemmaBAlt_map_Psi__63d805e8cd9c
import Theorems.hex_46.hex_b9.Thm_Formalism_MainNotions_LemmaBAlt_abs_entry_le_total
import Theorems.hex_d1.hex_9b.Thm_Formalism_MainNotions_LemmaBAlt_canonical_column_positive
import Theorems.hex_89.hex_6f.Thm_Formalism_MainNotions_LemmaBAlt_canonical_column_nonpositive
import Theorems.hex_71.hex_a3.Thm_Formalism_MainNotions_LemmaBAlt_weight_eq_of_eigen
import Theorems.hex_49.hex_4f.Thm_Formalism_MainNotions_LemmaBAlt_signed_column_count_eq
import Theorems.hex_5f.hex_49.Thm_Formalism_MainNotions_LemmaBAlt_gl_action_diag_column_product
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {N n : ℕ} (LL : Letters (Fin N))
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution {B : Fin N → ℕ} (Pa : PPath n N LL B) (R : Type*) [CommRing R]
    (m : Fin N × Fin n →₀ ℕ) (hm : m ∈ (Psi R Pa.mu (Ican Pa.mu)).support) : wtS LL Set.univ m = pEnd Pa.mu := by
  rw [← map_Psi' (Int.castRingHom R)] at hm
  have hm' := MvPolynomial.support_map_subset _ _ hm
  funext a
  refine weight_eq_of_eigen LL Set.univ a _ _ ?_ m hm'
  have h := gl_action_diag_column_product LL Pa a (Ican Pa.mu) (colRange Pa.mu)
  have hd : Dominant (pEnd Pa.mu) := Pa.dom _
  have hs : (∑ c ∈ colRange Pa.mu, (if 1 ≤ c then (if a ∈ Ican Pa.mu c then (1 : ℤ) else 0)
      else (if a ∈ Ican Pa.mu c then -1 else 0))) = pEnd Pa.mu a := by
    have hT := abs_entry_le_total Pa.mu (Fin.last N) a
    rw [abs_le] at hT
    rw [← signed_column_count_eq _ (pEnd Pa.mu a) hT.1 hT.2]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : 1 ≤ c
    · rw [if_pos hc, if_pos hc, canonical_column_positive hd hc]; simp
    · rw [if_neg hc, if_neg hc, canonical_column_nonpositive hd hc]; simp
  rw [hs] at h
  exact h
end Formalism.MainNotions.LemmaBAlt
