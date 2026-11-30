-- Prove2me | solution 1 for GlobalTheory.SgGrowth.normInt_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:25:33.983272+00:00
-- url     : https://prove2.me/submissions/811b0ca7-2db0-4f6a-908e-e111beb4c5d1

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsFolnerUWset
import Definitions.hex_17.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedSubgroupBesselHaarFiniteCompactPosOpenStatement
import Definitions.hex_f8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCompactNormBoundedBesselClosedSubgroupStatement
import Definitions.hex_0d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelUnitaryGroupOpNormPropertiesStatement
import Definitions.hex_b5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselOpNormPowerIntegralLtTopClosedSubgroup
import Theorems.hex_4a.hex_80.Thm_GlobalTheory_SgGrowth_volume_nbhdU_ne_zero
import Theorems.hex_a7.hex_e4.Thm_GlobalTheory_SgGrowth_isClosed_ballS
import Theorems.hex_56.hex_52.Thm_GlobalTheory_SgGrowth_measure_ballS_le
import Theorems.hex_83.hex_42.Thm_GlobalTheory_SgGrowth_finrank_Mt
import Theorems.hex_b7.hex_c8.Thm_GlobalTheory_T_besselModelUnitaryGroup_opNorm_properties
import Theorems.hex_dc.hex_5c.Thm_GlobalTheory_T_closedSubgroupBessel_haar_finite_compact_pos_open
import Theorems.hex_1a.hex_b2.Thm_GlobalTheory_T_isCompact_normBounded_besselClosedSubgroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.SgGrowth
variable {k r : ℕ}
attribute [local instance] isAddHaarMeasure_volume_Mt
namespace GlobalTheory.SgGrowth
theorem _root_.solution : ∀ (k r : ℕ) (S : Set (Mat k r)) (μ : Measure (Mt k r)) (A : ℝ),
    IsClosedSub k r S → IsHaarOn S μ → 2 * ((2 * r + k + 1 : ℕ) : ℝ) ^ 2 < A → normInt μ A < ⊤ := by
  intro k r S μ A hS hμ hA
  set d := Module.finrank ℝ (Mt k r) with hd
  have hdA : (d : ℝ) < A := by rw [hd, finrank_Mt]; exact hA
  have hA0 : 0 < A := lt_of_le_of_lt (Nat.cast_nonneg d) hdA
  set K := volume (Metric.ball (0 : Mt k r) 1) / volume (nbhdU k r) * μ (ballS S 2) with hKdef
  have hK : K < ⊤ := by
    have hV : μ (ballS S 2) < ⊤ := (GlobalTheory.T.closedSubgroupBessel_haar_finite_compact_pos_open k r S μ hS hμ).1 _ (GlobalTheory.T.isCompact_normBounded_besselClosedSubgroup k r S hS 2)
    exact ENNReal.mul_lt_top (ENNReal.div_lt_top measure_ball_lt_top.ne volume_nbhdU_ne_zero) hV
  set q : ℝ := (2 : ℝ) ^ d * (2 : ℝ) ^ (-A) with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    have : q = (2 : ℝ) ^ ((d : ℝ) + -A) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
    rw [this]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hconv : ∀ j : ℕ, ((2 : ℝ) ^ j) ^ (-A) = ((2 : ℝ) ^ (-A)) ^ j := fun j => by
    rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (-A)) j,
      ← Real.rpow_mul (by norm_num), mul_comm]
  have hae : ∀ᵐ x ∂μ, Matrix.of x ∈ S := by
    rw [ae_iff]; exact hμ.2.2.1
  have hpt : ∀ᵐ x ∂μ, ENNReal.ofReal (opn (Matrix.of x) ^ (-A)) ≤
      ∑' j : ℕ, (ballS S ((2 : ℝ) ^ (j + 1))).indicator (fun _ => ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-A))) x := by
    filter_upwards [hae] with x hx
    have h1 : 1 ≤ opn (Matrix.of x) := ((GlobalTheory.T.besselModelUnitaryGroup_opNorm_properties k r).1 _ (hS.1 hx)).2
    have hex : ∃ j : ℕ, opn (Matrix.of x) < (2 : ℝ) ^ (j + 1) := by
      obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (opn (Matrix.of x)) (by norm_num : (1 : ℝ) < 2)
      exact ⟨j, hj.trans (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self j))⟩
    classical
    set j := Nat.find hex with hjdef
    have hj : opn (Matrix.of x) < (2 : ℝ) ^ (j + 1) := Nat.find_spec hex
    have hj' : (2 : ℝ) ^ j ≤ opn (Matrix.of x) := by
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · rw [h0, pow_zero]; exact h1
      · have := Nat.find_min hex (show j - 1 < Nat.find hex by omega)
        rw [show Nat.find hex - 1 + 1 = j by omega] at this
        exact not_lt.1 this
    refine le_trans ?_ (ENNReal.le_tsum j)
    rw [Set.indicator_of_mem (show x ∈ ballS S ((2 : ℝ) ^ (j + 1)) from ⟨hx, hj.le⟩)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hj' hA0.le)
  have hmeasT : ∀ j : ℕ, MeasurableSet (ballS S ((2 : ℝ) ^ (j + 1))) := fun j =>
    (isClosed_ballS hS _).measurableSet
  unfold normInt
  calc ∫⁻ x, ENNReal.ofReal (opn (Matrix.of x) ^ (-A)) ∂μ
      ≤ ∫⁻ x, ∑' j : ℕ, (ballS S ((2 : ℝ) ^ (j + 1))).indicator
          (fun _ => ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-A))) x ∂μ := lintegral_mono_ae hpt
    _ = ∑' j : ℕ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-A)) * μ (ballS S ((2 : ℝ) ^ (j + 1))) := by
        rw [lintegral_tsum fun j => (measurable_const.indicator (hmeasT j)).aemeasurable]
        congr 1; funext j; exact lintegral_indicator_const (hmeasT j) _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal ((5 / 2 : ℝ) ^ d) * K * ENNReal.ofReal q ^ j := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        calc ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-A)) * μ (ballS S ((2 : ℝ) ^ (j + 1)))
            ≤ ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-A)) *
                (ENNReal.ofReal ((5 / 4 * (2 : ℝ) ^ (j + 1)) ^ d) * K) := by
              gcongr; exact measure_ballS_le hS hμ (by positivity)
          _ = ENNReal.ofReal ((5 / 2 : ℝ) ^ d) * K * ENNReal.ofReal q ^ j := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow hq0, hconv j]
              have e : ((2 : ℝ) ^ (-A)) ^ j * (5 / 4 * (2 : ℝ) ^ (j + 1)) ^ d = (5 / 2 : ℝ) ^ d * q ^ j := by
                rw [hqdef, show (5 / 2 : ℝ) = 5 / 4 * 2 by norm_num]; ring
              rw [e, ENNReal.ofReal_mul (by positivity)]; ring
    _ = ENNReal.ofReal ((5 / 2 : ℝ) ^ d) * K * ∑' j : ℕ, ENNReal.ofReal q ^ j := ENNReal.tsum_mul_left
    _ < ⊤ := by
        rw [ENNReal.tsum_geometric]
        refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK) ?_
        rw [ENNReal.inv_lt_top]
        exact tsub_pos_of_lt (ENNReal.ofReal_lt_one.2 hq1)
end GlobalTheory.SgGrowth
