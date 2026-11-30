-- Prove2me | solution 1 for Kyprianou.Ch05.levyBVInfiniteActivityAtomlessV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:28:34.365803+00:00
-- url     : https://prove2.me/submissions/d395da31-ef2b-468f-a496-500e9b962cc1

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Theorems.hex_d0.hex_1b.Thm_ProbabilityTheory_IsLevyMeasure_sigmaFinite
import Theorems.hex_2c.hex_35.Thm_ProbabilityTheory_IsLevyMeasure_zero_singleton
import Theorems.hex_3f.hex_c1.Thm_Kyprianou_Ch05_levyCosineDeficitIntegrableV1
import Theorems.hex_26.hex_89.Thm_Kyprianou_Ch05_levyZeroGaussianExponentNormSqV1
import Theorems.hex_59.hex_db.Thm_Kyprianou_Ch05_levyCosineDeficitMeanSmallV1
import Theorems.hex_15.hex_a4.Thm_Kyprianou_Ch05_charFunCosSinNormSqV1
import Theorems.hex_44.hex_89.Thm_Kyprianou_Ch05_atomlessOfVanishingWienerMeanV1
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- Wiener atomlessness from the cosine deficit of an infinite Levy measure. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (T : LevyKhintchineTriple)
    (hchar : ∀ (t : ℝ≥0) (ξ : ℝ),
      charFun (P.map (X t)) ξ =
        Complex.exp (((t : ℝ) : ℂ) *
          Kyprianou.Ch01.levyTripleExponent T ξ))
    (hBV : T.gaussianVariance = 0 ∧
      (∫⁻ y in Ioo (-1 : ℝ) 1,
        ENNReal.ofReal |y| ∂T.levyMeasure) < ⊤)
    (hInfinite : T.levyMeasure univ = ⊤) :
    ∀ t : ℝ≥0, 0 < t → ∀ x : ℝ, P {ω | X t ω = x} = 0 := by
  intro t ht x
  have hXmeas := Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P X hX t
  let μ := P.map (X t)
  letI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hXmeas
  letI : SigmaFinite T.levyMeasure :=
    ProbabilityTheory.IsLevyMeasure.sigmaFinite T.levyMeasure_isLevyMeasure
  have hz := ProbabilityTheory.IsLevyMeasure.zero_singleton T.levyMeasure_isLevyMeasure
  have hmean (ε : ℝ≥0∞) (hε : 0 < ε) :
      ∃ R : ℝ, ∀ U : ℝ, R ≤ U →
        (∫⁻ u in Icc (0 : ℝ) U, ENNReal.ofReal
          ((∫ z, Real.cos (u * z) ∂μ)^2 +
            (∫ z, Real.sin (u * z) ∂μ)^2) ∂volume) *
          (ENNReal.ofReal U)⁻¹ ≤ ε := by
    obtain ⟨R, hR⟩ := Kyprianou.Ch05.levyCosineDeficitMeanSmallV1
      T.levyMeasure hInfinite hz
      (Kyprianou.Ch05.levyCosineDeficitIntegrableV1 T.levyMeasure
        T.levyMeasure_isLevyMeasure) (t : ℝ) (by exact_mod_cast ht) ε hε
    refine ⟨R, fun U hU => ?_⟩
    have he (u : ℝ) : (∫ z, Real.cos (u * z) ∂μ)^2 +
        (∫ z, Real.sin (u * z) ∂μ)^2 =
          Real.exp (-2 * (t : ℝ) *
            (∫ z, 1 - Real.cos (u*z) ∂T.levyMeasure)) := by
      rw [Kyprianou.Ch05.charFunCosSinNormSqV1]
      change ‖charFun (P.map (X t)) u‖ ^ 2 = _
      rw [hchar t u, Kyprianou.Ch05.levyZeroGaussianExponentNormSqV1 T hBV.1]
    simp_rw [he]
    exact hR U hU
  have hAtom := Kyprianou.Ch05.atomlessOfVanishingWienerMeanV1
    μ id measurable_id hmean x
  have hsingle : μ {x} = 0 := by simpa [id, Set.setOf_eq_eq_singleton] using hAtom
  change (P.map (X t)) {x} = 0 at hsingle
  rw [Measure.map_apply_of_aemeasurable hXmeas (measurableSet_singleton x)] at hsingle
  exact hsingle

