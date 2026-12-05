-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.half_stable_difference_positive_return_probability
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:20:22.723244+00:00
-- url     : https://prove2.me/submissions/5bf085cf-dc85-4c21-ac3a-e6e04715664a

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_0b.hex_1f.Thm_Kyprianou_Ch08_StageB_half_stable_source_package
import Theorems.hex_97.hex_04.Thm_Kyprianou_Ch08_StageB_source_filtered_avram_exact_triplet
import Theorems.hex_fa.hex_02.Thm_Kyprianou_Ch08_StageB_half_stable_return_payoff_calculation
import Theorems.hex_3b.hex_0a.Thm_Kyprianou_Ch08_StageB_bvActualZeroReturnAfterRuinGeometry
import Theorems.hex_26.hex_db.Thm_Kyprianou_Ch08_StageB_originalReserveAndGenuineLeftLimitMeasurable
import Theorems.hex_76.hex_4a.Thm_Kyprianou_Ch08_StageB_strictRuinClockMeasurableAndPredictableSurvival
import Theorems.hex_4b.hex_46.Thm_AvramDividend_Classical_avram_p3_b_bvjump_original_predictable_le_product_space
import Theorems.hex_8b.hex_4f.Thm_AvramDividend_Classical_avram_p2_e_compensator_original_full_levy_sfinite

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
open AvramDividend.Classical Kyprianou.Ch08 Kyprianou.Ch08.StageB

/-- For unit time minus the half-stable subordinator, the actual positive
zero return has probability one half. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [P.IsComplete] (S : ℝ≥0 → Ω → ℝ)
    (hS : IsHalfStableSubordinator P S) (hM : ∀ t, Measurable (S t)) :
    (P {w | hitNegative (fun (t : ℝ≥0) w => (t : ℝ) - S t w) 0 w ≠ ⊤}).toReal = 1 / 2 := by
  obtain ⟨D, ψ, W, hX, hBV, hψ, hW, hψE, hΦ, _, hd⟩ :=
    half_stable_source_package P S hS hM
  obtain ⟨F, A, hA, hAc, hAσ, hAν, hAψ⟩ := source_filtered_avram_exact_triplet P D ψ hψ
  haveI : SFinite A.ν := avram_p2_e_compensator_original_full_levy_sfinite A
  have hABV : A.BoundedVariation := by
    rw [SpectrallyNegativeLevy.BoundedVariation, hAσ, hAν]
    exact hBV
  have hdA : A.drift = 1 := by
    simpa [SpectrallyNegativeLevy.drift, bvDrift, hAc, hAν] using hd
  have hEqA (β : ℝ) (hβ : 0 ≤ β) : A.ψ β = β - Real.sqrt (2 * β) :=
    (hAψ β hβ).trans (hψE β hβ)
  obtain ⟨hJoint, hLeft⟩ := originalReserveAndGenuineLeftLimitMeasurable A
  have hLeft' : Measurable (fun p : ℝ≥0 × Ω => Function.leftLim (fun u => A.X u p.2) p.1) :=
    hLeft.mono (avram_p3_b_bvjump_original_predictable_le_product_space F) le_rfl
  have hdPos : 0 < A.drift := by simpa [hdA] using (zero_lt_one : (0 : ℝ) < 1)
  have hG := bvActualZeroReturnAfterRuinGeometry P A hABV hdPos D hA hJoint hLeft'
  let τ := tauMinus A.X 0
  let r := fun w => (τ w).untopD 0
  have ht : (fun w => sInf {u : WithTop ℝ≥0 | ∃ t : ℝ≥0,
      u = (t : WithTop ℝ≥0) ∧ 0 < t ∧ A.X t w < 0}) = τ := by
    funext w
    unfold τ tauMinus
    apply congrArg sInf
    ext t
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨u, he, hu, hn⟩
      exact ⟨u, hu, he.symm, hn⟩
    · rintro ⟨u, hu, he, hn⟩
      exact ⟨u, he.symm, hu, hn⟩
  try dsimp only at hG
  have ht' (w : Ω) := congrFun ht w
  simp only [ht'] at hG
  have hTm : Measurable τ := (strictRuinClockMeasurableAndPredictableSurvival F A.X A.adapted A.rightCont).1
  have hEm : MeasurableSet {w | τ w ≠ ⊤} :=
    ((measurableSet_singleton (⊤ : WithTop ℝ≥0)).preimage hTm).compl
  have hStrictAtRuin : ∀ᵐ w ∂(P.restrict {w | τ w ≠ ⊤}), A.X (r w) w < 0 := by
    have hN : ∀ᵐ w ∂(P.restrict {w | τ w ≠ ⊤}), τ w ≠ ⊤ → A.X (r w) w < 0 :=
      ae_mono Measure.restrict_le_self hG.1
    filter_upwards [hN, self_mem_ae_restrict hEm] with w he hm
    exact he hm
  have hPostRuinReturn := hG.2
  rw [← hX]
  exact half_stable_return_payoff_calculation P A D hABV hBV hA hAν hJoint hLeft ψ W hψ hW
    hEqA hΦ hdA hd hStrictAtRuin hPostRuinReturn
