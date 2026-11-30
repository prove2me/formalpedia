-- Prove2me | solution 1 for Kyprianou.Ch06.undampedSignFromArctan
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T08:13:11.603288+00:00
-- url     : https://prove2.me/submissions/966eeaf9-8eb4-49de-9161-a0dc0cdf9f6d

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
theorem solution (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hAtom : Q {0} = 0)
    (hInt : IntegrableOn (fun t : ℝ => (charFun Q t).im / t) (Ioi 0))
    (hDamped : ∀ r : ℝ, 0 < r →
      (∫ t in Ioi (0 : ℝ), Real.exp (-r * t) * ((charFun Q t).im / t)) =
        ∫ x, Real.arctan (x / r) ∂Q) :
    Q (Ici (0 : ℝ)) = ENNReal.ofReal (1 / 2 +
      (∫ t in Ioi (0 : ℝ), (charFun Q t).im / t) / Real.pi) := by
  let f : ℝ → ℝ := fun t => (charFun Q t).im / t
  let g : ℝ → ℝ := fun x => (Ioi (0 : ℝ)).indicator (fun _ => Real.pi) x - Real.pi / 2
  have hl : Tendsto (fun s : ℝ => ∫ t in Ioi (0 : ℝ),
      Real.exp (-s⁻¹ * t) * f t) atTop (nhds (∫ t in Ioi (0 : ℝ), f t)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖f t‖)
    · exact Eventually.of_forall (fun s => ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).aestronglyMeasurable.mul hInt.aestronglyMeasurable))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr hs.le)) ht.le))
    · exact hInt.norm
    · filter_upwards [] with t
      have ht := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).neg.mul_const t)
      have he := Real.continuous_exp.continuousAt.tendsto.comp ht
      simpa using he.mul_const (f t)
  have hne : ∀ᵐ x ∂Q, x ≠ 0 := by
    rw [ae_iff]
    have he : {x : ℝ | ¬ x ≠ 0} = {0} := by ext x; simp
    rw [he,hAtom]
  have hr : Tendsto (fun s : ℝ => ∫ x, Real.arctan (x * s) ∂Q)
      atTop (nhds (∫ x, g x ∂Q)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => Real.pi / 2)
    · exact Eventually.of_forall (fun s => (Real.continuous_arctan.comp
        (continuous_id.mul continuous_const)).aestronglyMeasurable)
    · exact Eventually.of_forall (fun s => Eventually.of_forall (fun x =>
        (abs_le.mpr ⟨(Real.arctan_mem_Ioo (x * s)).1.le,
          (Real.arctan_mem_Ioo (x * s)).2.le⟩ : ‖Real.arctan (x * s)‖ ≤ Real.pi / 2)))
    · exact integrable_const _
    · filter_upwards [hne] with x hx
      rcases lt_or_gt_of_ne hx with hn | hp
      · have ht := tendsto_id.const_mul_atTop_of_neg hn
        have hh := Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds
        simpa [g, indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from not_lt.mpr hn.le)]
          using (show Tendsto (fun s : ℝ => Real.arctan (x * s)) atTop (nhds (-(Real.pi / 2))) from hh.comp ht)
      · have ht : Tendsto (fun s : ℝ => x * s) atTop atTop := by
          refine tendsto_atTop.2 (fun b => ?_)
          filter_upwards [eventually_ge_atTop (b / x)] with s hs
          exact (div_le_iff₀ hp).mp hs |>.trans_eq (mul_comm s x)
        have hh := Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
        have hg : g x = Real.pi / 2 := by
          rw [show g x = Real.pi - Real.pi / 2 by simp [g,hp]]
          ring
        rw [hg]
        exact hh.comp ht
  have heq : (fun s : ℝ => ∫ t in Ioi (0 : ℝ), Real.exp (-s⁻¹ * t) * f t) =ᶠ[atTop]
      (fun s : ℝ => ∫ x, Real.arctan (x * s) ∂Q) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    simpa [f, div_eq_mul_inv] using hDamped s⁻¹ (inv_pos.mpr hs)
  have hval := tendsto_nhds_unique (hl.congr' heq) hr
  have hgint : (∫ x, g x ∂Q) = Real.pi * (Q (Ioi (0 : ℝ))).toReal - Real.pi / 2 := by
    dsimp [g]
    rw [integral_sub ((integrable_const Real.pi).indicator measurableSet_Ioi) (integrable_const _)]
    rw [integral_indicator measurableSet_Ioi, integral_const, integral_const]
    simp [measureReal_def, Measure.restrict_apply, MeasurableSet.univ, smul_eq_mul, mul_comm]
  have hset : Q (Ioi (0 : ℝ)) = Q (Ici 0) := by
    apply measure_eq_measure_of_null_sdiff Ioi_subset_Ici_self
    have he : Ici (0 : ℝ) \ Ioi 0 = {0} := by ext x; simp
    rw [he,hAtom]
  rw [hgint,hset] at hval
  change Q (Ici (0 : ℝ)) = ENNReal.ofReal (1 / 2 + (∫ t in Ioi (0 : ℝ), f t) / Real.pi)
  rw [hval, show 1 / 2 + (Real.pi * (Q (Ici (0 : ℝ))).toReal - Real.pi / 2) /
      Real.pi = (Q (Ici (0 : ℝ))).toReal by field_simp [Real.pi_ne_zero]; ring]
  exact (ENNReal.ofReal_toReal (measure_ne_top Q _)).symm
