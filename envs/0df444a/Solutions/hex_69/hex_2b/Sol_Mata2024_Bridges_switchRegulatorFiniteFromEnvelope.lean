-- Prove2me | solution 1 for Mata2024.Bridges.switchRegulatorFiniteFromEnvelope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:54:48.815568+00:00
-- url     : https://prove2.me/submissions/26cecdf3-709d-42c7-baf9-26db37ec3c6d

import Theorems.hex_57.hex_2c.Thm_Mata2024_Bridges_discountedRegulatorsFromSegmentBounds
import Theorems.hex_8e.hex_36.Thm_Mata2024_Bridges_discountStieltjes
import Theorems.hex_b6.hex_e7.Thm_Mata2024_Bridges_regulatorPathDiscountClip
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (i : E) (R : ℝ≥0 → Ω → ℝ)
    (hA : ∀ᵐ ω ∂S.Pmap i, Monotone (fun u => R u ω) ∧ 0 ≤ R 0 ω ∧
      ∀ t, ContinuousWithinAt (fun u => R u ω) (Ici t) t)
    (a c : ℝ) (ha : 0 < a) (hkBound : ∀ j, a ≤ S.q j ∧ S.q j ≤ c)
    (hDisc : ∀ᵐ ω ∂S.Pmap i, Measurable (fun t : ℝ => S.q (S.H t.toNNReal ω)) ∧
      ∀ t : ℝ≥0, Real.exp (-c*(t : ℝ)) ≤ discount S t ω ∧ discount S t ω ≤ Real.exp (-a*(t : ℝ)))
    (B : ℕ → Ω → ℝ≥0∞)
    (hF : (∫⁻ ω, ∑' n, ENNReal.ofReal (Real.exp (-a*(epoch S n ω : ℝ)))*B n ω ∂S.Pmap i) < ⊤)
    (hBound : ∀ᵐ ω ∂S.Pmap i, ∀ t : ℝ≥0, ENNReal.ofReal (R t ω) ≤
      ∑' n, if epoch S n ω ≤ t then B n ω else 0) : switchNPV S i R < ⊤ := by
  let P := S.Pmap i
  let W (n : ℕ) (ω : Ω) := ENNReal.ofReal (Real.exp (-a*(epoch S n ω : ℝ)))
  let K (ω : Ω) := ∑' n,W n ω*B n ω
  have H : ∀ᵐ ω ∂P, (∫⁻ t, ENNReal.ofReal (discount S t.toNNReal ω)
      ∂pathMeasure (fun u => R u ω)) ≤ K ω := by
    filter_upwards [hDisc,hA,hBound] with ω hDs hR hPath
    let k (t : ℝ) := S.q (S.H t.toNNReal ω)
    let τ (n : ℕ) := epoch S n ω
    let D (t : ℝ) := Real.exp (-(∫ u in (0:ℝ)..t,k u))
    let C (t : ℝ≥0) := ∑' n, if τ n ≤ t then B n ω else 0
    have hk : Measurable k := hDs.1
    have hk' : ∀ t, a ≤ k t ∧ k t ≤ c := fun t => hkBound (S.H t.toNNReal ω)
    have hloc : LocallyIntegrable k volume := by
      apply locallyIntegrable_iff.mpr
      intro A hA
      haveI : IsFiniteMeasure (volume.restrict A) := ⟨by
        rw [Measure.restrict_apply_univ]
        exact hA.measure_lt_top⟩
      exact Integrable.of_bound hk.aestronglyMeasurable c (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs,abs_of_nonneg (ha.le.trans (hk' t).1)]
        exact (hk' t).2)
    have hb (t : ℝ≥0) :
        ENNReal.ofReal (R t ω) ≤ ENNReal.ofReal 0+C t+ENNReal.ofReal 0 := by
      simpa only [ENNReal.ofReal_zero,zero_add,add_zero] using hPath t
    have H' := Mata2024.Bridges.discountedRegulatorsFromSegmentBounds k hk hloc a c 0 ha hk'
      (fun t => R t ω) (fun _ => 0) hR.1 hR.2.1 hR.2.2
      monotone_const le_rfl (fun _ => continuousWithinAt_const) τ (fun n => B n ω) hb
    have hZero : (∫⁻ t, ENNReal.ofReal (D t) ∂Noba2021.pathMeasure (fun _ => 0)) = 0 := by
      rw [Mata2024.Bridges.discountStieltjes k hk hloc a c ha hk' (fun _ => 0)
        monotone_const le_rfl (fun _ => continuousWithinAt_const)]
      simp
    have hClip := Mata2024.Bridges.regulatorPathDiscountClip (fun t => R t ω)
      hR.1 hR.2.1 hR.2.2 (ENNReal.ofReal ∘ D)
    change (∫⁻ t, ENNReal.ofReal (discount S t.toNNReal ω) ∂pathMeasure (fun u => R u ω)) =
      ∫⁻ t, ENNReal.ofReal (D t) ∂Noba2021.pathMeasure (fun u => R u ω) at hClip
    rw [hClip]
    change (∫⁻ t, ENNReal.ofReal (D t) ∂Noba2021.pathMeasure (fun u => R u ω)) ≤
      ENNReal.ofReal 0+(∑' n, ENNReal.ofReal (D (τ n : ℝ))*B n ω)+
        (∫⁻ t, ENNReal.ofReal (D t) ∂Noba2021.pathMeasure (fun _ => 0)) at H'
    rw [hZero,ENNReal.ofReal_zero,zero_add,add_zero] at H'
    exact H'.trans (ENNReal.tsum_le_tsum (fun n =>
      mul_le_mul' (ENNReal.ofReal_le_ofReal ((hDs.2 (τ n)).2)) le_rfl))
  exact (lintegral_mono_ae H).trans_lt hF
