-- Prove2me | solution 1 for Kyprianou.Ch05.levyZeroPolarToAllViaPoissonV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:30:15.627695+00:00
-- url     : https://prove2.me/submissions/8f4efc65-ce5a-4009-aa51-b1426d861366

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Theorems.hex_db.hex_43.Thm_Kyprianou_Ch03_levyCommonMeasurableVersionV1
import Theorems.hex_de.hex_46.Thm_Kyprianou_Ch01_independentLevyProductSum
import Theorems.hex_7c.hex_17.Thm_Kyprianou_Ch01_isLevyProcess_realScale
import Theorems.hex_b7.hex_bb.Thm_Kyprianou_Ch05_integerCountPerturbationAtomlessV1
import Theorems.hex_11.hex_8b.Thm_Kyprianou_Ch05_finiteCountPerturbationNullRangeV1
import Theorems.hex_9d.hex_2f.Thm_Kyprianou_Ch05_positiveCountSectionTransfersPolarityV1
import Theorems.hex_8a.hex_db.Thm_Kyprianou_Ch05_rateOneRealPoissonCountExistsV1
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Use a common measurable version and independent rate-one Poisson count. The scaled product sum is Levy, has atomless marginals and null closed ranges by the established perturbation lemmas. Universal zero polarity therefore implies zero hit probability for the perturbed process; positive count-one product sections transfer this to the original process. -/
theorem solution
    (hZero : ∀ {Ω : Type} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℝ≥0 → Ω → ℝ), IsLevyProcess X P →
      (∀ t : ℝ≥0, 0 < t → ∀ x : ℝ, P {ω | X t ω = x} = 0) →
      (∀ᵐ ω ∂P, ∀ T : ℝ≥0, volume (closure ((fun t => X t ω) '' Icc 0 T)) = 0) →
      P {ω | ∃ t : ℝ≥0, 0 < t ∧ X t ω = 0} = 0)
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hAtom : ∀ t : ℝ≥0, 0 < t → ∀ x : ℝ, P {ω | X t ω = x} = 0)
    (hRange : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      volume (closure ((fun t => X t ω) '' Icc 0 T)) = 0) :
    ∀ x : ℝ, P {ω | ∃ t : ℝ≥0, 0 < t ∧ X t ω = x} = 0 := by
  obtain ⟨Y, hY, hYm, he⟩ := Kyprianou.Ch03.levyCommonMeasurableVersionV1 P X hX
  obtain ⟨Λ, mΛ, Q, hQ, N, hN, hNm, hMono, hOne⟩ := Kyprianou.Ch05.rateOneRealPoissonCountExistsV1
  letI : MeasurableSpace Λ := mΛ
  let _ : IsProbabilityMeasure Q := hQ
  have hYa (t : ℝ≥0) (ht : 0 < t) (z : ℝ) : P {w | Y t w = z} = 0 := by
    rw [← hAtom t ht z]
    apply measure_congr
    filter_upwards [he] with w hw
    change (Y t w = z) = (X t w = z)
    rw [hw t]
  intro x
  let Z : ℝ≥0 → Ω × Λ → ℝ := fun t p => Y t p.1 - x * (N t p.2 : ℝ)
  have hZ : IsLevyProcess Z (P.prod Q) := by
    have hScaled := Kyprianou.Ch01.isLevyProcess_realScale Q
      (fun t w => (N t w : ℝ)) (-x) hN
    have hSm (t : ℝ≥0) : Measurable (fun w => -x * (N t w : ℝ)) :=
      measurable_const.mul ((measurable_of_countable _).comp (hNm t))
    simpa only [Z, sub_eq_add_neg, neg_mul] using
      Kyprianou.Ch01.independentLevyProductSum P Q Y
        (fun t w => -x * (N t w : ℝ)) hY hScaled hYm hSm
  have hZa (t : ℝ≥0) (ht : 0 < t) (z : ℝ) : (P.prod Q) {p | Z t p = z} = 0 :=
    Kyprianou.Ch05.integerCountPerturbationAtomlessV1 P Q (Y t) (N t)
      x (hYm t) (hYa t ht) z
  have hR : ∀ᵐ p ∂P.prod Q, ∀ T : ℝ≥0,
      volume (closure ((fun t => Z t p) '' Icc 0 T)) = 0 := by
    have h1 := (Measure.quasiMeasurePreserving_fst (μ := P) (ν := Q)).tendsto_ae.eventually he
    have h2 := (Measure.quasiMeasurePreserving_fst (μ := P) (ν := Q)).tendsto_ae.eventually hRange
    have h3 := (Measure.quasiMeasurePreserving_snd (μ := P) (ν := Q)).tendsto_ae.eventually hMono
    filter_upwards [h1, h2, h3] with p hp hr hn T
    have hBound : ∀ t ∈ Icc 0 T, N t p.2 ≤ N T p.2 := fun t ht => hn ht.2
    have hPath : (fun t => Y t p.1) = (fun t => X t p.1) := funext hp
    exact Kyprianou.Ch05.finiteCountPerturbationNullRangeV1
      (fun t => Y t p.1) (fun t => N t p.2) x T (N T p.2) hBound
      (by rw [hPath]; exact hr T)
  have hRet : (P.prod Q) {p | ∃ t : ℝ≥0, 0 < t ∧ Z t p = 0} = 0 :=
    @hZero (Ω × Λ) inferInstance (P.prod Q) inferInstance Z hZ hZa hR
  have hHit := Kyprianou.Ch05.positiveCountSectionTransfersPolarityV1
    P Q Y N x hOne hRet
  rw [← hHit]
  apply measure_congr
  filter_upwards [he] with w hw
  change (∃ t : ℝ≥0, 0 < t ∧ X t w = x) = (∃ t : ℝ≥0, 0 < t ∧ Y t w = x)
  simp only [hw]

