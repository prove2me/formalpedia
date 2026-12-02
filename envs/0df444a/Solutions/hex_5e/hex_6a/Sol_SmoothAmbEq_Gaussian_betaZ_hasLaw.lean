-- Prove2me | solution 1 for SmoothAmbEq.Gaussian.betaZ_hasLaw
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:56:55.591942+00:00
-- url     : https://prove2.me/submissions/4f798dfa-4abd-4fa5-a670-82b292a27424

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_68.hex_91.Def_SmoothAmbEq_Gaussian_InsideSystem

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

open SmoothAmbEq.Gaussian

theorem solution (M : Model) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (W : ℝ≥0 → Ω → ℝ) (hW : IsBrownianReal W P) (z β : ℝ) {t s : ℝ}
    (ht : 0 ≤ t) (hts : t ≤ s) :
    HasLaw (betaZ M W z t β s)
      (gaussianReal (M.ζ s * (β / M.ζ t + z * (s - t) / M.σ ^ 2))
        (M.ζ s ^ 2 * (s - t) / M.σ ^ 2).toNNReal) P := by
  have hD := hW.toIsPreBrownianReal.hasLaw_sub s.toNNReal t.toNNReal
  set A := M.ζ s * (β / M.ζ t + z * (s - t) / M.σ ^ 2) with hA
  set c := M.ζ s / M.σ with hc
  have hf : HasLaw (fun x : ℝ => c * x + A)
      (gaussianReal A ((c ^ 2).toNNReal * nndist s.toNNReal.1 t.toNNReal.1))
      (gaussianReal 0 (nndist s.toNNReal.1 t.toNNReal.1)) := by
    refine ⟨by fun_prop, ?_⟩
    rw [show (fun x : ℝ => c * x + A) = (· + A) ∘ (c * ·) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_add_const]
    simp only [mul_zero, zero_add]
    congr 2
    apply NNReal.eq
    simp [Real.coe_toNNReal _ (sq_nonneg c)]
  have := hf.comp hD
  convert this using 2
  · funext ω
    simp only [Function.comp, betaZ, Pi.sub_apply, hc, hA]
    ring
  · have hσ := M.hσ
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (by have := sub_nonneg.2 hts; positivity)]
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg c), coe_nndist, Real.dist_eq]
    have e1 : s.toNNReal.1 = s := Real.coe_toNNReal _ (ht.trans hts)
    have e2 : t.toNNReal.1 = t := Real.coe_toNNReal _ ht
    rw [e1, e2, abs_of_nonneg (sub_nonneg.2 hts), hc]
    ring

