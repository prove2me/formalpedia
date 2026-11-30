-- Prove2me | solution 1 for Kyprianou.Ch05.canonicalPositivePoissonStationaryIncrementsV1WeightedV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:45:57.531162+00:00
-- url     : https://prove2.me/submissions/4857cb42-3b91-4a55-8ee9-45c796c78b47

import Theorems.hex_02.hex_59.Thm_Kyprianou_Ch05_positivePoissonStripMeasurableAmbientV1WeightedV1
import Theorems.hex_75.hex_4e.Thm_Kyprianou_Ch05_positivePoissonStripCharacteristicV1WeightedV1
import Theorems.hex_f3.hex_23.Thm_Kyprianou_Ch05_positivePoissonPathIncrementStripV1WeightedV1
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_20.hex_6e.Def_Kyprianou_Ch04_PoissonCompensationSetting
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Mathlib.Data.ENNReal.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Defs
open MeasureTheory ProbabilityTheory Filter Set Complex Topology Kyprianou.Ch05
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false
theorem solution
    {E : Type} [MeasurableSpace E] [Nonempty E]
    (q : E → ℝ) (hq : Measurable q)
    {Lambda : Type} [MeasurableSpace Lambda]
    (Q : Measure Lambda) [IsProbabilityMeasure Q]
    (Pi : Measure E) [SigmaFinite Pi]
    (K : ℕ → Lambda → ℕ) (Z : ℕ → ℕ → Lambda → ℝ × E)
    (hd : IsPoissonPointFamily K Z ((volume : Measure ℝ).prod Pi) Q)
    (hint : Integrable (fun z : E => min (1 : ℝ) |q z|) Pi)
    (d : ℝ) :
    HasStationaryIncrements (fun (t : NNReal) (w : Lambda) =>
      d * (t : ℝ) + (∫⁻ z in Ioc (0 : ℝ) (t : ℝ) ×ˢ {y : E | 0 < q y},
        ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)).toReal) Q := by
  intro s h
  let G (a b : ℝ) (w : Lambda) := (∫⁻ z in Ioc a b ×ˢ {y : E | 0 < q y},
    ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)).toReal
  have hm (a b : ℝ) : Measurable (G a b) :=
    positivePoissonStripMeasurableAmbientV1WeightedV1 q hq Q Pi K Z hd hint a b
  have hi : IdentDistrib (G s (s+h : NNReal)) (G 0 h) Q Q := by
    refine ⟨(hm _ _).aemeasurable,(hm _ _).aemeasurable,?_⟩
    letI : IsProbabilityMeasure (Q.map (G s (s+h : NNReal))) :=
      Measure.isProbabilityMeasure_map (hm (s : ℝ) ((s+h : NNReal) : ℝ)).aemeasurable
    letI : IsProbabilityMeasure (Q.map (G 0 h)) :=
      Measure.isProbabilityMeasure_map (hm 0 (h : ℝ)).aemeasurable
    apply Measure.ext_of_charFun
    funext u
    change charFun (Q.map (G s (s+h : NNReal))) u = charFun (Q.map (G 0 h)) u
    dsimp only [G]
    rw [positivePoissonStripCharacteristicV1WeightedV1 q hq Q Pi K Z hd hint _ _ u
      (by exact_mod_cast (le_add_of_nonneg_right (zero_le : 0 ≤ h) : s ≤ s+h)),
      positivePoissonStripCharacteristicV1WeightedV1 q hq Q Pi K Z hd hint 0 _ u h.coe_nonneg]
    simp [NNReal.coe_add]
  have hj := hi.comp (u := fun y : ℝ => d*(h : ℝ)+y) (by fun_prop)
  have hAE := positivePoissonPathIncrementStripV1WeightedV1 q hq Q Pi K Z hd hint d
  have ha : (fun w => d*(h : ℝ)+G s (s+h : NNReal) w) =ᵐ[Q]
      increment (fun (t : NNReal) (w : Lambda) =>
        d*(t : ℝ)+ (G 0 t w)) s (s+h) := by
    filter_upwards [hAE] with w hw
    have he := hw s (s+h) (le_add_of_nonneg_right (zero_le : 0 ≤ h))
    simpa [G,increment,NNReal.coe_add] using he.symm
  have hb : (fun w => d*(h : ℝ)+G 0 h w) =ᵐ[Q]
      increment (fun (t : NNReal) (w : Lambda) =>
        d*(t : ℝ)+ (G 0 t w)) 0 h := by
    filter_upwards [hAE] with w hw
    simpa [G,increment] using (hw 0 h zero_le).symm
  exact (IdentDistrib.of_ae_eq hj.aemeasurable_fst ha).symm.trans
    (hj.trans (IdentDistrib.of_ae_eq hj.aemeasurable_snd hb))
