-- Prove2me | solution 1 for PI.AmpRootJacW.norm_cU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:05:54.936243+00:00
-- url     : https://prove2.me/submissions/61ad3dca-6279-4114-af16-8328209b8b4b

import Definitions.hex_11.hex_fd.Def_Formalism_PeriodIntegrals_AmpRoot
import Definitions.hex_89.hex_9e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_SUpPowEqZero
import Definitions.hex_55.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_BlkLt
import Definitions.hex_f2.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupJacobian_ContinuousRootCoords
import Theorems.hex_fb.hex_09.Thm_P2M_PI_AmpRootJacW_norm_pt__53f4af14314d
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_bc.hex_72.Thm_P2M_PI_AmpRootCommon_pt__ne_1da47916dca9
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


section
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
namespace PI.AmpRootJacW
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon
variable {k r : ℕ}
private theorem ptEntry_pv_eq_of_blockIdx_eq : ∀ (bs : List (ℂ × ℕ)) (i j : ℕ), blockIdx bs i = blockIdx bs j →
    i < (bs.map Prod.snd).sum → j < (bs.map Prod.snd).sum → ptEntry bs i (pv bs i) = ptEntry bs j (pv bs j)
  | [], i, _, _, h, _ => by simp at h
  | (t, s) :: bs, i, j, hb, hi', hj' => by
    simp only [List.map_cons, List.sum_cons] at hi' hj'
    by_cases hi : i < s <;> by_cases hj : j < s
    · have e1 : i + (s - 1 - i) + 1 = s := by omega
      have e2 : j + (s - 1 - j) + 1 = s := by omega
      have l1 : s - 1 - i < s := by omega
      have l2 : s - 1 - j < s := by omega
      simp only [pv, ptEntry, hi, hj, l1, l2, e1, e2, and_self, ↓reduceIte]
    · simp only [blockIdx, hi, hj, ↓reduceIte] at hb
      omega
    · simp only [blockIdx, hi, hj, ↓reduceIte] at hb
      omega
    · have hb' : blockIdx bs (i - s) = blockIdx bs (j - s) := by
        simp only [blockIdx, hi, hj, ↓reduceIte] at hb
        omega
      have ih := ptEntry_pv_eq_of_blockIdx_eq bs (i - s) (j - s) hb' (by omega) (by omega)
      have g1 : s ≤ i := by omega
      have g2 : s ≤ j := by omega
      have g3 : s ≤ s + pv bs (i - s) := Nat.le_add_right _ _
      have g4 : s ≤ s + pv bs (j - s) := Nat.le_add_right _ _
      simp only [pv, ptEntry, hi, hj, g1, g2, g3, g4, false_and, and_self, ↓reduceIte,
        Nat.add_sub_cancel_left, ih]
end PI.AmpRootJacW
end
end

set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
open PI PI.AmpRootJacW
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon
variable {k r : ℕ}
namespace PI.AmpRootJacW
theorem _root_.solution (p : Point ℂ (r + 1)) (q : rootPat p) : ‖cU p q‖ = 1 := by
  obtain ⟨_, hb⟩ := (mem_rootPat (i := q.1.1) (j := q.1.2)).mp q.2
  have hs : (p.1.map Prod.snd).sum = r + 1 := p.2.2
  have h1 := q.1.1.2
  have h2 := q.1.2.2
  have e : ‖ptζ p q.1.2‖ = ‖ptζ p q.1.1‖ := by
    rw [norm_ptζ, norm_ptζ, ptEntry_pv_eq_of_blockIdx_eq p.1 q.1.2.val q.1.1.val hb.symm (by omega) (by omega)]
  have hne : ‖ptζ p q.1.1‖ ≠ 0 := norm_ne_zero_iff.mpr (ptζ_ne p _)
  simp only [cU, norm_div, norm_star, e]
  exact div_self hne
end PI.AmpRootJacW
