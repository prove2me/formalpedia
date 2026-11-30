-- Prove2me | solution 1 for Kyprianou.Ch04.finiteTailBandTerminalEnergyV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:56:13.388587+00:00
-- url     : https://prove2.me/submissions/ae72d5dd-b204-4e19-9730-cd87b4d639c0

import Theorems.hex_2b.hex_02.Thm_Kyprianou_Ch04_finiteTailBandDataV1
import Theorems.hex_1a.hex_c9.Thm_Kyprianou_Ch04_klsGeneralRegionVarianceBoundV1
import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Topology
set_option autoImplicit false
/-- The terminal rectangular energy is bounded by time times the small-jump quadratic tail. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [SigmaFinite ν]
    (hν : IsLevyMeasure ν) (N : PoissonRandomMeasure.{0,0,0} P ν)
    (a b : ℝ) (ha : 0 < a) (hb : b < 1) (t T : NNReal) (ht : t ≤ T) :
    let B : Set ℝ := {x | a < |x| ∧ |x| ≤ b}
    let D := fun w => (∫ z in Ioc (0:ℝ) (t:ℝ) ×ˢ B, z.2 ∂(N.N w)) -
      (t:ℝ)*∫ x in B, x ∂ν
    (∫⁻ w, (‖D w‖₊ : ENNReal)^2 ∂P) ≤
      ENNReal.ofReal ((T:ℝ)*(∫⁻ z in {z : ℝ | |z| ≤ b}, ENNReal.ofReal (z^2) ∂ν).toReal) := by
  intro B D
  obtain ⟨hm,hf,hi,h2,hE⟩ := Kyprianou.Ch04.finiteTailBandDataV1 ν hν a b ha hb
  obtain ⟨hI,hV⟩ := Kyprianou.Ch04.klsGeneralRegionVarianceBoundV1 P ν N B hm hf h2 t
  have he (w : Ω) : (‖D w‖₊ : ENNReal)^2 = ENNReal.ofReal ((D w)^2) := by
    rw [← sq_abs (D w), ENNReal.ofReal_pow (abs_nonneg _)]
    congr 1
    change ‖D w‖ₑ = ENNReal.ofReal |D w|
    simpa only [Real.norm_eq_abs] using (ofReal_norm_eq_enorm (D w)).symm
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun w => sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine hV.trans ?_
  exact mul_le_mul (by exact_mod_cast ht) hE (integral_nonneg fun _ => sq_nonneg _) (by positivity)
