-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC3.continuousZeroEnergy
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:13:32.654491+00:00
-- url     : https://prove2.me/submissions/7b5a6340-43d2-46e1-bef6-d2bb7dba045b

import Theorems.hex_a3.hex_ae.Thm_Kyprianou_Ch06_WorkerC3_quadraticIncrementBoundAntitone
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false

/-- A continuous process with zero initial energy and a uniform quadratic energy increment bound vanishes indistinguishably. -/
theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (M : NNReal → Omega → ℝ) (K : ℝ)
    (hc : ∀ᵐ w ∂P, Continuous (fun r => M r w))
    (h0 : ∀ᵐ w ∂P, M 0 w = 0)
    (hi : ∀ r, Integrable (fun w => (M r w)^2) P)
    (hq : ∀ s t : NNReal, s ≤ t →
      (∫ w, (M t w)^2 ∂P) ≤ (∫ w, (M s w)^2 ∂P) + K * ((t:ℝ)-(s:ℝ))^2) :
    ∀ᵐ w ∂P, ∀ r, M r w = 0 := by
  let f : ℝ → ℝ := fun r => ∫ w, (M r.toNNReal w)^2 ∂P
  have hbound : ∀ a b : ℝ, 0 ≤ a → a ≤ b → f b ≤ f a + K * (b-a)^2 := by
    intro a b ha hab
    simpa [f, Real.coe_toNNReal a ha, Real.coe_toNNReal b (ha.trans hab)] using
      hq a.toNNReal b.toNNReal (Real.toNNReal_mono hab)
  have hf := Kyprianou.Ch06.WorkerC3.quadraticIncrementBoundAntitone f K hbound
  have hzero : f 0 = 0 := by
    simp only [f,Real.toNNReal_zero]
    calc
      (∫ w, (M 0 w)^2 ∂P) = ∫ _ : Omega, (0:ℝ) ∂P := by
        apply integral_congr_ae
        filter_upwards [h0] with w hw
        simp [hw]
      _ = 0 := by simp
  have hE (r : NNReal) : ∀ᵐ w ∂P, M r w = 0 := by
    have hb := hf 0 (r:ℝ) le_rfl r.coe_nonneg
    rw [hzero] at hb
    have hb' : (∫ w, (M r w)^2 ∂P) ≤ 0 := by simpa [f] using hb
    have hn : 0 ≤ᵐ[P] (fun w => (M r w)^2) :=
      Eventually.of_forall fun w => sq_nonneg _
    have hz := (integral_eq_zero_iff_of_nonneg_ae hn (hi r)).mp
      (le_antisymm hb' (integral_nonneg fun w => sq_nonneg _))
    filter_upwards [hz] with w hw
    have hsq : (M r w)^2 = 0 := hw
    exact (sq_eq_zero_iff.mp hsq)
  have hrat : ∀ᵐ w ∂P, ∀ q : ℚ, M (q:ℝ).toNNReal w = 0 :=
    ae_all_iff.mpr fun q => hE (q:ℝ).toNNReal
  filter_upwards [hc,hrat] with w hw hq'
  have he : (fun x : ℝ => M x.toNNReal w) = fun _ => (0:ℝ) := by
    apply (Rat.denseRange_cast (𝕜 := ℝ)).equalizer
      (hw.comp continuous_real_toNNReal) continuous_const
    funext q
    exact hq' q
  intro r
  simpa using congrFun he (r:ℝ)
