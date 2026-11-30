-- Prove2me | solution 1 for Kyprianou.Ch05.positivePoissonAllTimeMassFiniteV1WeightedV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:37:47.398157+00:00
-- url     : https://prove2.me/submissions/130aaa5e-5b8b-490a-8b63-6bbed333db49

import Mathlib
import Theorems.hex_44.hex_c3.Thm_Kyprianou_Ch05_positivePoissonStripMassFiniteV1WeightedV1
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_20.hex_6e.Def_Kyprianou_Ch04_PoissonCompensationSetting
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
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
    (hint : Integrable (fun z : E => min (1 : ℝ) |q z|) Pi) :
    ∀ᵐ w ∂Q, ∀ t : NNReal, (∫⁻ z in Ioc (0 : ℝ) (t : ℝ) ×ˢ ({y : E | 0 < q y}),
      ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)) < ⊤ := by
  have hn : ∀ n : ℕ, ∀ᵐ w ∂Q,
      (∫⁻ z in Ioc (0 : ℝ) (n : ℝ) ×ˢ ({y : E | 0 < q y}),
        ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)) < ⊤ :=
    fun n => positivePoissonStripMassFiniteV1WeightedV1 q hq Q Pi K Z hd hint 0 n
  filter_upwards [ae_all_iff.2 hn] with w hw
  intro t
  obtain ⟨n,hn⟩ := exists_nat_ge (t : ℝ)
  exact (lintegral_mono_set (show Ioc (0 : ℝ) (t : ℝ) ×ˢ ({y : E | 0 < q y}) ⊆
    Ioc (0 : ℝ) (n : ℝ) ×ˢ ({y : E | 0 < q y}) from
    fun z hz => ⟨⟨hz.1.1,hz.1.2.trans hn⟩,hz.2⟩)).trans_lt (hw n)
