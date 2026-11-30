-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.Gt_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:48:09.26366+00:00
-- url     : https://prove2.me/submissions/c1ec435d-00d7-44fe-be5e-bcd1fcdf0b41

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
import Theorems.hex_9a.hex_14.Thm_Formalism_MainNotions_ColumnSystems_Pf_finsum_curry3
import Theorems.hex_60.hex_e0.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsChain_anti_last
import Theorems.hex_a3.hex_b7.Thm_Formalism_MainNotions_ColumnSystems_Pf_hockey_fin
import Theorems.hex_33.hex_46.Thm_Formalism_MainNotions_ColumnSystems_Pf_Gt_support_finite
import Theorems.hex_d1.hex_e2.Thm_Formalism_MainNotions_ColumnSystems_Pf_finsum_mulQ
import Theorems.hex_c9.hex_25.Thm_Formalism_MainNotions_ColumnSystems_Pf_mul_finsumQ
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Function
open Classical
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (hCD : ChainDimAt) (hNB : NumBranchAt) {s r : ℕ} (hr : 1 ≤ r) (LLk : ChainLetters (2 * s + 1)) (B : ℕ) :
    ∑ᶠ t, Gt (r := r) LLk B t = (∏ i, (sdXi (r + 1) (LLk.deg i) : ℚ)) * (sd r B : ℚ) := by
  rw [finsum_curry3 _ (Gt_support_finite hCD LLk B)]
  have hin : ∀ (mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ) (lam : Fin r → ℤ),
      ∑ᶠ jp : ℕ, Gt LLk B (mu, lam, jp) =
        (if IsChain LLk mu ∧ Inter (mu (Fin.last _)) lam then wdim lam else 0) * (sd r B : ℚ) := by
    intro mu lam
    rw [← hockey_fin r B hr, mul_finsumQ]
    refine finsum_congr fun jp => ?_
    unfold Gt
    dsimp only
    by_cases h1 : IsChain LLk mu ∧ Inter (mu (Fin.last _)) lam <;> by_cases h2 : jp ≤ B
    · rw [if_pos ⟨h1.1, h1.2, h2⟩, if_pos h1, if_pos h2]
    · rw [if_neg (fun h => h2 h.2.2), if_pos h1, if_neg h2, mul_zero]
    · rw [if_neg (fun h => h1 ⟨h.1, h.2.1⟩), if_neg h1, zero_mul]
    · rw [if_neg (fun h => h1 ⟨h.1, h.2.1⟩), if_neg h1, zero_mul]
  have hmid : ∀ mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ,
      ∑ᶠ lam : Fin r → ℤ, ∑ᶠ jp : ℕ, Gt LLk B (mu, lam, jp) =
        (if IsChain LLk mu then wdim (mu (Fin.last _)) else 0) * (sd r B : ℚ) := by
    intro mu
    rw [finsum_congr (hin mu), ← finsum_mulQ]
    congr 1
    by_cases hc : IsChain LLk mu
    · rw [if_pos hc, hNB r (mu (Fin.last _)) (IsChain.anti_last hc)]
      refine finsum_congr fun lam => ?_
      by_cases hI : ∀ i : Fin r, mu (Fin.last _) i.succ ≤ lam i ∧ lam i ≤ mu (Fin.last _) i.castSucc
      · rw [if_pos (show IsChain LLk mu ∧ Inter (mu (Fin.last _)) lam from ⟨hc, hI⟩), if_pos hI]
      · rw [if_neg (show ¬ (IsChain LLk mu ∧ Inter (mu (Fin.last _)) lam) from fun h => hI h.2), if_neg hI]
    · rw [if_neg hc]
      exact finsum_eq_zero_of_forall_eq_zero fun lam => if_neg (fun h => hc h.1)
  rw [finsum_congr hmid, ← finsum_mulQ]
  congr 1
  rw [← hCD (2 * s + 1) (r + 1) LLk]
  unfold chainSum
  refine finsum_congr fun mu => ?_
  by_cases hc : IsChain LLk mu
  · rw [if_pos hc, if_pos]
    exact ⟨hc, fun k => k.elim0⟩
  · rw [if_neg hc, if_neg]
    exact fun h => hc h.1
end Formalism.MainNotions.ColumnSystems.Pf
