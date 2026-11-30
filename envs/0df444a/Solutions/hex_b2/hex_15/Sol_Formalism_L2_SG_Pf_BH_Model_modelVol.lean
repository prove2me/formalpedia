-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BH.Model.modelVol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:00:06.901896+00:00
-- url     : https://prove2.me/submissions/34f576c3-baf6-4367-ade2-e57008e1fe51

import Mathlib
import Definitions.hex_fa.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHVolS
import Definitions.hex_9a.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHModel
import Theorems.hex_93.hex_61.Thm_Formalism_L2_SG_Pf_BH_Model_euclid_prod
import Theorems.hex_61.hex_68.Thm_Formalism_L2_SG_Pf_BH_Model_euclid_cast
import Theorems.hex_b9.hex_0d.Thm_Formalism_L2_SG_Pf_BH_Model_ip_to_euclid
import Theorems.hex_c6.hex_36.Thm_Formalism_L2_SG_Pf_BH_Model_cpow_step
import Theorems.hex_94.hex_c4.Thm_Formalism_L2_SG_Pf_BH_Model_enn_sq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open MeasureTheory Filter Topology
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH Formalism.L2.SG.Pf.BH.Model
namespace Formalism.L2.SG.Pf.BH.Model
theorem _root_.solution : Formalism.L2.SG.Pf.BH.ModelVol := by
  intro E1 E2 _ _ _ _ _ _ _ _ _ _ r s hs
  set G : ℝ → ℝ≥0∞ := fun t => if t < s ^ 2 then 1 else 0 with hG
  have hGm : Measurable G := Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hs2 : 0 < s ^ 2 := by positivity

  have hint : ∀ (c : Fin r → ℂ) (y1 : E1) (y2 : E2) (y3 : E1),
      (if (‖y1‖₊ : ℝ≥0∞) ^ 2 + ENNReal.ofReal (2 * ∑ a, ‖c a - 1‖ ^ 2) + (‖y2‖₊ : ℝ≥0∞) ^ 2 + (‖y3‖₊ : ℝ≥0∞) ^ 2 <
          ENNReal.ofReal (s ^ 2) then (1 : ℝ≥0∞) else 0) =
        G (2 * ∑ a, ‖c a - 1‖ ^ 2 + (‖y1‖ ^ 2 + (‖y2‖ ^ 2 + ‖y3‖ ^ 2))) := by
    intro c y1 y2 y3
    have hB : 0 ≤ 2 * ∑ a, ‖c a - 1‖ ^ 2 := by positivity
    rw [enn_sq, enn_sq, enn_sq, ← ENNReal.ofReal_add (by positivity) hB, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    simp only [ENNReal.ofReal_lt_ofReal_iff hs2, hG]
    split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; linarith)
  simp_rw [hint]

  have step : ∀ B : ℝ, ∫⁻ y1 : E1, ∫⁻ y2 : E2, ∫⁻ y3 : E1, G (B + (‖y1‖ ^ 2 + (‖y2‖ ^ 2 + ‖y3‖ ^ 2))) =
      ∫⁻ w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E1 + (Module.finrank ℝ E2 + Module.finrank ℝ E1))),
        G (B + ‖w‖ ^ 2) := by
    intro B
    have s3 : ∀ t : ℝ, ∫⁻ y2 : E2, ∫⁻ y3 : E1, G (B + (t + (‖y2‖ ^ 2 + ‖y3‖ ^ 2))) =
        ∫⁻ z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E2 + Module.finrank ℝ E1)), G (B + (t + ‖z‖ ^ 2)) := by
      intro t
      have a1 : ∀ y2 : E2, ∫⁻ y3 : E1, G (B + (t + (‖y2‖ ^ 2 + ‖y3‖ ^ 2))) =
          ∫⁻ x3 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E1)), G (B + (t + (‖y2‖ ^ 2 + ‖x3‖ ^ 2))) :=
        fun y2 => ip_to_euclid E1 (fun u => G (B + (t + (‖y2‖ ^ 2 + u))))
      simp_rw [a1]
      rw [ip_to_euclid E2 (fun u => ∫⁻ x3 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E1)), G (B + (t + (u + ‖x3‖ ^ 2))))]
      exact euclid_prod _ _ (fun u => G (B + (t + u))) (hGm.comp (by fun_prop))
    simp_rw [s3]
    rw [ip_to_euclid E1 (fun u => ∫⁻ z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E2 + Module.finrank ℝ E1)),
      G (B + (u + ‖z‖ ^ 2)))]
    exact euclid_prod _ _ (fun u => G (B + u)) (hGm.comp (by fun_prop))
  simp_rw [step]

  have htr := lintegral_add_left_eq_self (μ := (volume : Measure (Fin r → ℂ)))
    (fun c : Fin r → ℂ => ∫⁻ w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E1 + (Module.finrank ℝ E2 + Module.finrank ℝ E1))),
      G (2 * ∑ a, ‖c a - 1‖ ^ 2 + ‖w‖ ^ 2)) 1
  rw [← htr]
  simp only [Pi.add_apply, Pi.one_apply, add_sub_cancel_left]
  rw [cpow_step r _ G hGm]

  have hball : ∀ (n : ℕ), ∫⁻ z : EuclideanSpace ℝ (Fin n), G (‖z‖ ^ 2) = volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) s) := by
    intro n
    rw [← lintegral_indicator_one measurableSet_ball]
    refine lintegral_congr fun z => ?_
    simp only [hG, Set.indicator, Metric.mem_ball, dist_zero_right, Pi.one_apply]
    congr 1
    apply propext
    constructor
    · intro h; exact lt_of_pow_lt_pow_left₀ 2 hs.le h
    · intro h; exact pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
  rw [euclid_cast _ (2 * Module.finrank ℝ E1 + 2 * r + Module.finrank ℝ E2) (by ring) G, hball,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
  simp
end Formalism.L2.SG.Pf.BH.Model
