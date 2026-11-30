-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LineChainProof.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:40:28.782347+00:00
-- url     : https://prove2.me/submissions/8c9aa0f3-575c-49a3-8e20-3490c1fbc63f

import Mathlib
import Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
import Definitions.hex_dc.hex_1e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IntegrableOfLtTop
import Theorems.hex_2a.hex_93.Thm_GlobalTheory_CompanionTheory_LineChainProof_wt_nonneg
import Theorems.hex_e2.hex_fe.Thm_GlobalTheory_CompanionTheory_LineChainProof_iint_le
import Theorems.hex_27.hex_01.Thm_GlobalTheory_CompanionTheory_LineChainProof_step_pos
import Theorems.hex_2c.hex_a4.Thm_GlobalTheory_CompanionTheory_LineChainProof_step_neg
import Theorems.hex_95.hex_65.Thm_GlobalTheory_CompanionTheory_LineChainProof_init_bound
import Theorems.hex_1d.hex_83.Thm_GlobalTheory_CompanionTheory_LineChainProof_unit_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LineChainProof
namespace GlobalTheory.CompanionTheory.LineChainProof
theorem _root_.solution {z : ℂ} {R : ℝ} (ha : z.re + R ≠ 0) : ∃ K : ℝ, 0 < K ∧
    ∀ u g : ℝ → ℂ, Continuous u → Continuous g →
      (∀ t, 0 ≤ t → HasDerivAt u (z * u t + g t) t) →
      IntegrableOn (wt R u) (Ioi 0) → IntegrableOn (wt R g) (Ioi 0) →
      ∫ t in Ioi (0 : ℝ), wt R u t ≤
        K * ((∫ t in Ioc (0 : ℝ) 1, ‖u t‖ ^ 2) + ∫ t in Ioi (0 : ℝ), wt R g t) := by
  rcases lt_or_gt_of_ne ha with h | h
  · obtain ⟨b, hae⟩ : ∃ b, z.re + R = -b := ⟨-(z.re + R), by ring⟩
    have hb : 0 < b := by linarith
    have hE : 0 < Real.exp (2 * |R|) := Real.exp_pos _
    refine ⟨((2 + 2 * b) * Real.exp (2 * |R|) + (1 + 1 / b)) / b, by positivity, ?_⟩
    intro u g hu hg hd iu ig
    have hP := fun T hT => iint_le ig (wt_nonneg R g) (T := T) hT
    have h1 := step_neg hae hb hu hg hd iu hP
    have h2 := init_bound hae hb hu hg hd hP
    have h3 := unit_le (R := R) hu
    have hX : 0 ≤ ∫ t in Ioc (0 : ℝ) 1, ‖u t‖ ^ 2 := integral_nonneg fun t => by positivity
    have hW : 0 ≤ ∫ t in Ioi (0 : ℝ), wt R g t := integral_nonneg (wt_nonneg R g)
    generalize (∫ t in Ioc (0 : ℝ) 1, ‖u t‖ ^ 2) = X at *
    generalize (∫ t in Ioi (0 : ℝ), wt R g t) = P at *
    generalize (∫ t in Ioi (0 : ℝ), wt R u t) = W at *
    generalize Real.exp (2 * |R|) = E at *
    have h4 : (2 + 2 * b) * (∫ t in (0 : ℝ)..1, wt R u t) ≤ (2 + 2 * b) * (E * X) := by gcongr
    have hD : 0 ≤ (2 + 2 * b) * E := by positivity
    have hQ : 0 ≤ 1 + 1 / b := by positivity
    have e : b * (((2 + 2 * b) * E + (1 + 1 / b)) / b * (X + P)) =
        ((2 + 2 * b) * E + (1 + 1 / b)) * (X + P) := by
      field_simp
    have e2 : P / b = 1 / b * P := by ring
    refine le_of_mul_le_mul_left ?_ hb
    rw [e]
    nlinarith [mul_nonneg hD hW, mul_nonneg hQ hX]
  · obtain ⟨a, hae⟩ : ∃ a, z.re + R = a := ⟨_, rfl⟩
    have ha' : 0 < a := by linarith
    refine ⟨1 / (a * a), by positivity, ?_⟩
    intro u g hu hg hd iu ig
    have hP := fun T hT => iint_le ig (wt_nonneg R g) (T := T) hT
    have h1 := step_pos hae ha' hu hg hd iu hP
    have hX : 0 ≤ ∫ t in Ioc (0 : ℝ) 1, ‖u t‖ ^ 2 := integral_nonneg fun t => by positivity
    generalize (∫ t in Ioc (0 : ℝ) 1, ‖u t‖ ^ 2) = X at *
    generalize (∫ t in Ioi (0 : ℝ), wt R g t) = P at *
    generalize (∫ t in Ioi (0 : ℝ), wt R u t) = W at *
    have e : a * (1 / (a * a) * (X + P)) = X / a + P / a := by
      field_simp
    refine le_of_mul_le_mul_left ?_ ha'
    rw [e]
    have : 0 ≤ X / a := by positivity
    linarith
end GlobalTheory.CompanionTheory.LineChainProof
