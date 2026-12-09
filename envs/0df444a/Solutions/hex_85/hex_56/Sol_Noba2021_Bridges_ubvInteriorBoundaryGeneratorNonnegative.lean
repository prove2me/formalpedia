-- Prove2me | solution 1 for Noba2021.Bridges.ubvInteriorBoundaryGeneratorNonnegative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:38:46.108972+00:00
-- url     : https://prove2.me/submissions/77d78818-d5c7-4de7-985a-db2454172bb4

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_7e.hex_34.Thm_Noba2021_generator_continuous
import Theorems.hex_f3.hex_a3.Thm_Noba2021_Bridges_interiorAeNonnegativeBoundary
import Theorems.hex_dc.hex_75.Thm_Noba2021_Bridges_continuousDensityNonpositive
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (hUBV : ¬BV M) (w d e : ℝ → ℝ) (a q : ℝ) (ha : 0<a)
    (hC : Cline2 w d e) (hA : AntitoneOn d (Ioi 0)) (he : e a=0)
    (hG : ∀ x∈Ioo (0:ℝ) a, generator M w d e x-q*w x=0) :
    0≤generator M w d e a-q*w a := by
  let J (x : ℝ) := ∫ z, jumpIntegrand w d x z ∂M.ν
  let K (x : ℝ) := M.γ*d x+J x-q*w x
  let σ : ℝ := (M.σ2:ℝ)/2
  have hJ : ContinuousOn J (Ioi 0) :=
    (Noba2021.generator_continuous P F M hM w d e hC.1 (fun _ => hC)).2 hUBV
  have hK : ContinuousOn K (Ioi 0) := ((hC.2.1.const_mul M.γ).add hJ).sub (hC.1.1.continuousOn.const_mul q)
  have hKc : ContinuousAt K a := (hK a ha).continuousAt (Ioi_mem_nhds ha)
  have hI (x : ℝ) (hx : x∈Ioo (0:ℝ) a) : K x+σ*e x=0 := by
    have H := hG x hx
    unfold K J σ generator at *
    linarith
  have hAE : ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) a), 0≤K x := by
    rcases eq_or_lt_of_le (show 0≤σ by unfold σ; positivity) with hz|hp
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have H := hI x hx
      rw [← hz,zero_mul,add_zero] at H
      exact H.ge
    · have heq : EqOn e (fun x => -K x/σ) (Ioo 0 a) := by
        intro x hx
        apply (eq_div_iff hp.ne').mpr
        linarith [hI x hx]
      have hEc : ContinuousOn e (Ioo 0 a) :=
        (((hK.mono Ioo_subset_Ioi_self).neg).div_const σ).congr heq
      have heN := Noba2021.Bridges.continuousDensityNonpositive d e a hC.2.2.2 hA hEc
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have H := mul_nonpos_of_nonneg_of_nonpos hp.le (heN x hx)
      linarith [hI x hx]
  have H := Noba2021.Bridges.interiorAeNonnegativeBoundary K a ha hKc hAE
  simpa only [generator,he,mul_zero,add_zero,K,J] using H
