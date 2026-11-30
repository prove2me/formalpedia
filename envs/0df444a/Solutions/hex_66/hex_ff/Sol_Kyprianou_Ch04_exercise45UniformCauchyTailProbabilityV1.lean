-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45UniformCauchyTailProbabilityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:12:02.519295+00:00
-- url     : https://prove2.me/submissions/955ae053-a64a-454a-8a20-514965caef89

import Theorems.hex_bf.hex_fc.Thm_Kyprianou_Ch04_exercise45FullTailRectangleBoundV1
import Theorems.hex_4f.hex_e5.Thm_Kyprianou_Ch04_smallJumpContinuousQuadraticTailV1
import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Topology
set_option autoImplicit false
/-- The rectangular probability bound tends to zero with the Levy quadratic tail. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (hν : IsLevyMeasure ν)
    (N : PoissonRandomMeasure.{0,0,0} P ν)
    (hZero : ∀ᵐ w ∂P, N.N w ({0} ×ˢ (univ : Set ℝ)) = 0) :
    let A : ℝ → NNReal → Ω → ℝ := fun e t w =>
      (∫ z in Icc (0:ℝ) (t:ℝ) ×ˢ {x : ℝ | e < |x| ∧ |x| < 1},
        z.2 ∂(N.N w)) - (t:ℝ)*∫ x in {x : ℝ | e < |x| ∧ |x| < 1}, x ∂ν
    ∀ (T : NNReal) (δ : ℝ), 0 < δ →
      Tendsto (fun n : ℕ => (P {w | ∃ r q : ℝ,
        0 < r ∧ r < 1/((n:ℝ)+1) ∧ 0 < q ∧ q < 1/((n:ℝ)+1) ∧
        ∃ t ≤ T, δ ≤ |A r t w-A q t w|}).toReal) atTop (nhds 0) := by
  intro A T δ hδ
  let b : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  let q : ℝ → ℝ := fun r =>
    (∫⁻ z in {z : ℝ | |z| ≤ r}, ENNReal.ofReal (z^2) ∂ν).toReal
  have hb : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hbpos (n : ℕ) : 0 < b n := by dsimp [b]; positivity
  have hb' : Tendsto b atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hb,Eventually.of_forall hbpos⟩
  have hq : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [q,Function.comp_def] using (ENNReal.tendsto_toReal (a := 0) (by simp)).comp
      (Kyprianou.Ch04.smallJumpContinuousQuadraticTailV1 ν hν)
  have hlim : Tendsto (fun n => 16*(T:ℝ)*q (b n)/(δ/4)^2) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := 16*(T:ℝ))).mul (hq.comp hb')).div_const ((δ/4)^2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall fun n => ENNReal.toReal_nonneg
  filter_upwards [hb.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn
  have h := Kyprianou.Ch04.exercise45FullTailRectangleBoundV1 P ν hν N hZero
    (b n) (hbpos n) hn T δ hδ
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans
    (le_of_eq (ENNReal.toReal_ofReal (by positivity)))
