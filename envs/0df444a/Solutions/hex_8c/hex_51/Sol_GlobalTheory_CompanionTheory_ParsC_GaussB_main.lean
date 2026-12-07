-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ParsC.GaussB.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:40:38.70969+00:00
-- url     : https://prove2.me/submissions/db038dca-0702-4ae5-b8ca-8a1d4efd29ad

import Mathlib
import Definitions.hex_16.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableBoundedMulWeightFive
import Definitions.hex_c8.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSecondGaussDeriv
import Theorems.hex_7c.hex_92.Thm_GlobalTheory_CompanionTheory_ParsC_GaussB_Kf_nonneg
import Theorems.hex_d1.hex_22.Thm_GlobalTheory_CompanionTheory_ParsC_GaussB_Kf_le
import Theorems.hex_68.hex_91.Thm_GlobalTheory_CompanionTheory_ParsC_GaussB_Ks_int
import Theorems.hex_cc.hex_56.Thm_GlobalTheory_CompanionTheory_ParsC_GaussB_Ks_integral
import Theorems.hex_e5.hex_85.Thm_GlobalTheory_CompanionTheory_ParsC_GaussB_gw_pos
import Theorems.hex_3f.hex_40.Thm_GlobalTheory_CompanionTheory_ParsC_GaussB_gw_le
import Theorems.hex_36.hex_25.Thm_GlobalTheory_CompanionTheory_ParsC_GaussB_gw_cont
import Theorems.hex_04.hex_e4.Thm_GlobalTheory_CompanionTheory_ParsC_GaussB_continuous_firstGaussDeriv
import Theorems.hex_b4.hex_40.Thm_GlobalTheory_CompanionTheory_ParsC_GaussB_continuous_secondGaussDeriv
import Theorems.hex_2d.hex_3a.Thm_GlobalTheory_CompanionTheory_ParsC_GaussB_firstGaussDeriv_bound
import Theorems.hex_92.hex_0a.Thm_GlobalTheory_CompanionTheory_ParsC_GaussB_two_pi_le
import Theorems.hex_40.hex_5a.Thm_GlobalTheory_CompanionTheory_ParsC_GaussB_secondGaussDeriv_bound
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.ParsC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ParsC GlobalTheory.CompanionTheory.ParsC.GaussB
namespace GlobalTheory.CompanionTheory.ParsC.GaussB
theorem _root_.solution : ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ v c : ℂ,
    (∀ w, 0 ≤ gw ε v w ∧ gw ε v w ≤ 1) ∧ Continuous (gw ε v) ∧ Continuous (G1 ε v c) ∧ Continuous (G2 ε v c) ∧
    (∀ w, |G1 ε v c w| ≤ B * ε * ‖c‖) ∧ (∀ w, |G2 ε v c w| ≤ B * ‖c‖ ^ 2) ∧
    Integrable (fun w => |G1 ε v c w|) ∧ (∫ w, |G1 ε v c w|) ≤ B * ‖c‖ / ε ∧
    Integrable (fun w => |G2 ε v c w|) ∧ (∫ w, |G2 ε v c w|) ≤ B * ‖c‖ ^ 2 := by
  set I : ℝ := ∫ w, Kf w with hI
  have hI0 : 0 ≤ I := integral_nonneg Kf_nonneg
  have hP : 0 < 4 * Real.pi ^ 2 := by have := Real.pi_pos; positivity
  have hP2 := two_pi_le
  have h2P : 0 < 2 * Real.pi := by have := Real.pi_pos; positivity
  refine ⟨4 * Real.pi ^ 2 * (216 + I), by positivity, fun ε hε hε1 v c => ?_⟩
  have hc0 : 0 ≤ ‖c‖ := norm_nonneg _
  have hB1 : 4 * Real.pi ^ 2 * 216 ≤ 4 * Real.pi ^ 2 * (216 + I) := by gcongr; linarith
  have hB2 : 4 * Real.pi ^ 2 * I ≤ 4 * Real.pi ^ 2 * (216 + I) := by gcongr; linarith
  have hB3 : 2 * Real.pi * I ≤ 4 * Real.pi ^ 2 * I := by gcongr
  have hB4 : 2 * Real.pi * 216 ≤ 4 * Real.pi ^ 2 * 216 := by gcongr
  have hK := Ks_int ε hε v
  have hKI := Ks_integral ε hε v
  have hi1 : Integrable (fun w => |G1 ε v c w|) :=
    (hK.const_mul (2 * Real.pi * ε * ‖c‖)).mono' (continuous_firstGaussDeriv ε v c).abs.aestronglyMeasurable
      (Eventually.of_forall fun w => by
        rw [Real.norm_of_nonneg (abs_nonneg _)]; exact firstGaussDeriv_bound ε hε v c w)
  have hi2 : Integrable (fun w => |G2 ε v c w|) :=
    (hK.const_mul (4 * Real.pi ^ 2 * ε ^ 2 * ‖c‖ ^ 2)).mono' (continuous_secondGaussDeriv ε v c).abs.aestronglyMeasurable
      (Eventually.of_forall fun w => by
        rw [Real.norm_of_nonneg (abs_nonneg _)]; exact secondGaussDeriv_bound ε hε v c w)
  refine ⟨fun w => ⟨(gw_pos ε v w).le, gw_le ε v w⟩, gw_cont ε v, continuous_firstGaussDeriv ε v c, continuous_secondGaussDeriv ε v c,
    fun w => ?_, fun w => ?_, hi1, ?_, hi2, ?_⟩
  · calc |G1 ε v c w| ≤ 2 * Real.pi * ε * ‖c‖ * Kf (ε • (w - v)) := firstGaussDeriv_bound ε hε v c w
      _ ≤ 2 * Real.pi * ε * ‖c‖ * 216 := by gcongr; exact Kf_le _
      _ = (2 * Real.pi * 216) * ε * ‖c‖ := by ring
      _ ≤ (4 * Real.pi ^ 2 * (216 + I)) * ε * ‖c‖ := by gcongr; linarith
  · have he : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
    calc |G2 ε v c w| ≤ 4 * Real.pi ^ 2 * ε ^ 2 * ‖c‖ ^ 2 * Kf (ε • (w - v)) := secondGaussDeriv_bound ε hε v c w
      _ ≤ 4 * Real.pi ^ 2 * 1 * ‖c‖ ^ 2 * 216 :=
          mul_le_mul (by gcongr) (Kf_le _) (Kf_nonneg _) (by positivity)
      _ = (4 * Real.pi ^ 2 * 216) * ‖c‖ ^ 2 := by ring
      _ ≤ (4 * Real.pi ^ 2 * (216 + I)) * ‖c‖ ^ 2 := by gcongr
  · have h1 : (∫ w, |G1 ε v c w|) ≤ ∫ w, 2 * Real.pi * ε * ‖c‖ * Kf (ε • (w - v)) :=
      integral_mono hi1 (hK.const_mul _) (fun w => firstGaussDeriv_bound ε hε v c w)
    rw [integral_const_mul, hKI, ← hI] at h1
    refine h1.trans (le_of_eq_of_le ?_ (?_ : (2 * Real.pi * I) * ‖c‖ / ε ≤ _))
    · field_simp
    · gcongr
      linarith
  · have h1 : (∫ w, |G2 ε v c w|) ≤ ∫ w, 4 * Real.pi ^ 2 * ε ^ 2 * ‖c‖ ^ 2 * Kf (ε • (w - v)) :=
      integral_mono hi2 (hK.const_mul _) (fun w => secondGaussDeriv_bound ε hε v c w)
    rw [integral_const_mul, hKI, ← hI] at h1
    refine h1.trans (le_of_eq_of_le ?_ (?_ : (4 * Real.pi ^ 2 * I) * ‖c‖ ^ 2 ≤ _))
    · field_simp
    · gcongr
end GlobalTheory.CompanionTheory.ParsC.GaussB
