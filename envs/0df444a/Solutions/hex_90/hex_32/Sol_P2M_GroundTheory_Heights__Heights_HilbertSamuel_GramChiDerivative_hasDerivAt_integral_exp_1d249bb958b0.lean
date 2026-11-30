-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramChiDerivative_hasDerivAt_integral_exp_1d249bb958b0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:19:28.874267+00:00
-- url     : https://prove2.me/submissions/905af6b1-565c-4c19-a657-13466c2984d2

import Mathlib
import Definitions.hex_f7.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGramChiDerivative
import Definitions.hex_88.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIntegralOfBergman
import Definitions.hex_5d.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMetricChange
import Definitions.hex_76.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_HasDerivAtDet
import Definitions.hex_df.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGramChiDerivative
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology Metric ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M IntegralOfBergman
open scoped ComplexConjugate InnerProductSpace Matrix ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GramChiDerivative
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X} {L : HolLineBundle A}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GramChiDerivative
theorem _root_.solution [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {F : X → ℂ} {u : X → ℝ} (hF : Continuous F)
    (hu : Continuous u) (c t : ℝ) :
    HasDerivAt (fun s ↦ ∫ x, F x * ((Real.exp (c * s * u x) : ℝ) : ℂ) ∂μ)
      (∫ x, F x * ((c * u x * Real.exp (c * t * u x) : ℝ) : ℂ) ∂μ) t := by
  obtain ⟨MF, hMF⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  obtain ⟨MU, hMU⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  have hcont : ∀ s, Continuous fun x ↦ F x * ((Real.exp (c * s * u x) : ℝ) : ℂ) := fun s ↦
    hF.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul hu)))
  have hcont' : Continuous fun x ↦ F x * ((c * u x * Real.exp (c * t * u x) : ℝ) : ℂ) :=
    hF.mul (Complex.continuous_ofReal.comp ((continuous_const.mul hu).mul
      (Real.continuous_exp.comp (continuous_const.mul hu))))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s x ↦ F x * ((Real.exp (c * s * u x) : ℝ) : ℂ))
    (F' := fun s x ↦ F x * ((c * u x * Real.exp (c * s * u x) : ℝ) : ℂ))
    (bound := fun _ ↦ MF * (|c| * MU * Real.exp (|c| * (|t| + 1) * MU)))
    (ball_mem_nhds t zero_lt_one) (Eventually.of_forall fun s ↦ (hcont s).aestronglyMeasurable)
    ((hcont t).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact)
    hcont'.aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · refine ae_of_all _ fun a s hs ↦ ?_
    have hF0 : ‖F a‖ ≤ MF := hMF a (mem_univ a)
    have hU0 : |u a| ≤ MU := by simpa [Real.norm_eq_abs] using hMU a (mem_univ a)
    have hMF0 : 0 ≤ MF := (norm_nonneg _).trans hF0
    have hMU0 : 0 ≤ MU := (abs_nonneg _).trans hU0
    have hs' : |s| ≤ |t| + 1 := by
      have h1 := mem_ball.1 hs
      rw [Real.dist_eq] at h1
      have h2 := abs_sub_abs_le_abs_sub s t
      linarith
    have hexp : c * s * u a ≤ |c| * (|t| + 1) * MU := by
      calc c * s * u a ≤ |c * s * u a| := le_abs_self _
        _ = |c| * |s| * |u a| := by rw [abs_mul, abs_mul]
        _ ≤ |c| * (|t| + 1) * MU :=
          mul_le_mul (mul_le_mul_of_nonneg_left hs' (abs_nonneg c)) hU0 (abs_nonneg _)
            (mul_nonneg (abs_nonneg c) (by positivity))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, Real.abs_exp]
    exact mul_le_mul hF0 (mul_le_mul (mul_le_mul_of_nonneg_left hU0 (abs_nonneg c))
      (Real.exp_le_exp.2 hexp) (Real.exp_pos _).le (mul_nonneg (abs_nonneg c) hMU0))
      (by positivity) hMF0
  · refine ae_of_all _ fun a s _ ↦ ?_
    have h1 : HasDerivAt (fun r ↦ c * r * u a) (c * u a) s := by
      simpa using ((hasDerivAt_id s).const_mul c).mul_const (u a)
    have h3 := h1.exp.ofReal_comp
    refine (h3.const_mul (F a)).congr_deriv ?_
    push_cast
    ring
end GroundTheory.Heights₂.Heights.HilbertSamuel.GramChiDerivative
