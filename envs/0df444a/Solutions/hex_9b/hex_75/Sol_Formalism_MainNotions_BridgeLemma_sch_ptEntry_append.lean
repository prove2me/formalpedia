-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.sch_ptEntry_append
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:36:44.882133+00:00
-- url     : https://prove2.me/submissions/8849760e-9bb1-4aa7-a3d2-4c8f9e5099cf

import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
import Definitions.hex_f9.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellSchur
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S Matrix
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {K : Type} [Zero K] (δ : K) : ∀ (bs : List (K × ℕ)) (i j : ℕ),
    i ≤ (bs.map Prod.snd).sum → j ≤ (bs.map Prod.snd).sum →
    ptEntry (bs ++ [(δ, 1)]) i j =
      if i < (bs.map Prod.snd).sum ∧ j < (bs.map Prod.snd).sum then ptEntry bs i j
      else if i = (bs.map Prod.snd).sum ∧ j = (bs.map Prod.snd).sum then δ else 0
  | [], i, j, hi, hj => by
    simp only [List.map_nil, List.sum_nil, Nat.le_zero_eq] at hi hj
    subst hi hj
    simp [ptEntry]
  | (t, s) :: bs, i, j, hi, hj => by
    simp only [List.map_cons, List.sum_cons] at hi hj ⊢
    simp only [List.cons_append, ptEntry]
    by_cases h1 : i < s ∧ j < s
    · rw [if_pos h1, if_pos (⟨by omega, by omega⟩ : i < s + (bs.map Prod.snd).sum ∧ j < s + (bs.map Prod.snd).sum), if_pos h1]
    · rw [if_neg h1]
      by_cases h2 : s ≤ i ∧ s ≤ j
      · rw [if_pos h2, solution δ bs (i - s) (j - s) (by omega) (by omega)]
        by_cases h3 : i < s + (bs.map Prod.snd).sum ∧ j < s + (bs.map Prod.snd).sum
        · rw [if_pos h3, if_pos (⟨by omega, by omega⟩ : i - s < (bs.map Prod.snd).sum ∧ j - s < (bs.map Prod.snd).sum), if_neg h1, if_pos h2]
        · rw [if_neg h3, if_neg (by omega : ¬ (i - s < (bs.map Prod.snd).sum ∧ j - s < (bs.map Prod.snd).sum))]
          by_cases h4 : i = s + (bs.map Prod.snd).sum ∧ j = s + (bs.map Prod.snd).sum
          · rw [if_pos h4, if_pos (⟨by omega, by omega⟩ : i - s = (bs.map Prod.snd).sum ∧ j - s = (bs.map Prod.snd).sum)]
          · rw [if_neg h4, if_neg (by omega : ¬ (i - s = (bs.map Prod.snd).sum ∧ j - s = (bs.map Prod.snd).sum))]
      · rw [if_neg h2]
        rw [if_neg (by omega : ¬ (i = s + (bs.map Prod.snd).sum ∧ j = s + (bs.map Prod.snd).sum)), if_neg h1, if_neg h2]
        simp
end Formalism.MainNotions.BridgeLemma
