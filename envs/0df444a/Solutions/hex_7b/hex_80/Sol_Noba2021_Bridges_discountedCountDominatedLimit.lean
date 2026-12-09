-- Prove2me | solution 1 for Noba2021.Bridges.discountedCountDominatedLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:35:15.280639+00:00
-- url     : https://prove2.me/submissions/e5a9c3ed-f44d-4c38-818f-2cafc7e68143

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_79.hex_ee.Thm_Noba2021_Bridges_discountedCountingLaplace
import Theorems.hex_bd.hex_f2.Thm_Noba2021_Bridges_expectedDiscountedRenewalMass
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (q : ℝ) (hq : 0 < q)
    (T : ℕ → Ω → WithTop ℝ≥0) (hT : ∀ i, Measurable (T i))
    (hS : Summable (fun i => ∫ ω, disc q (T i ω) ∂P))
    (A : ℕ → Ω → ℝ → ℝ≥0∞)
    (hM : ∀ n, Measurable (fun z : Ω × ℝ => A n z.1 z.2)) :
    let C (ω : Ω) (t : ℝ) :=
      ∑' i, if T i ω ≤ (t.toNNReal:WithTop ℝ≥0) then (1:ℝ≥0∞) else 0
    (∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)),
      (∀ n, A n ω t ≤ C ω t) ∧ Tendsto (fun n => A n ω t) atTop (𝓝 (C ω t))) →
    Tendsto (fun n => ∫⁻ ω, ∫⁻ t in Ici (0:ℝ),
        ENNReal.ofReal (q*Real.exp (-q*t))*A n ω t ∂volume ∂P) atTop
      (𝓝 (ENNReal.ofReal (∑' i, ∫ ω, disc q (T i ω) ∂P))) := by
  dsimp only
  intro hD
  let C (ω : Ω) (t : ℝ) :=
    ∑' i, if T i ω ≤ (t.toNNReal:WithTop ℝ≥0) then (1:ℝ≥0∞) else 0
  let w (t : ℝ) := ENNReal.ofReal (q*Real.exp (-q*t))
  let J (ω : Ω) := ∫⁻ t in Ici (0:ℝ), w t*C ω t ∂volume
  let Jn (n : ℕ) (ω : Ω) := ∫⁻ t in Ici (0:ℝ), w t*A n ω t ∂volume
  have hw : Measurable w := by unfold w; fun_prop
  have hJn (n : ℕ) : Measurable (Jn n) :=
    ((hw.comp measurable_snd).mul (hM n)).lintegral_prod_right'
  have hJ (ω : Ω) : J ω = ∑' i, ENNReal.ofReal (disc q (T i ω)) :=
    Noba2021.Bridges.discountedCountingLaplace (fun i => T i ω) q hq
  have hE := Noba2021.Bridges.expectedDiscountedRenewalMass P q hq T hT hS
  have hJE : (∫⁻ ω, J ω ∂P) = ENNReal.ofReal (∑' i, ∫ ω, disc q (T i ω) ∂P) := by
    simp_rw [hJ]; exact hE.1
  change Tendsto (fun n => ∫⁻ ω, Jn n ω ∂P) atTop (𝓝 _)
  rw [← hJE]
  refine tendsto_lintegral_of_dominated_convergence' J (fun n => (hJn n).aemeasurable)
    (fun n => ?_) (hJE.trans_ne ENNReal.ofReal_ne_top) ?_
  · filter_upwards [hD] with ω h
    apply lintegral_mono_ae
    filter_upwards [h] with t ht
    exact mul_le_mul_right (ht.1 n) _
  · filter_upwards [hD,hE.2] with ω h hF
    change Tendsto (fun n => ∫⁻ t in Ici (0:ℝ), w t*A n ω t ∂volume) atTop (𝓝 (J ω))
    have hj : J ω ≠ ⊤ := (hJ ω).trans_ne hF.ne
    refine tendsto_lintegral_of_dominated_convergence (fun t => w t*C ω t)
      (fun n => ?_) (fun n => ?_) hj ?_
    · exact hw.mul ((hM n).comp (measurable_const.prodMk measurable_id))
    · filter_upwards [h] with t ht
      exact mul_le_mul_right (ht.1 n) _
    · filter_upwards [h] with t ht
      exact (ENNReal.continuous_const_mul (a := w t) ENNReal.ofReal_ne_top).tendsto _ |>.comp ht.2
