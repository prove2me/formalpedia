-- Prove2me | solution 1 for Kyprianou.Ch07.levyEricksonTransferFromIIDCriteria
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:44:06.021678+00:00
-- url     : https://prove2.me/submissions/c6147ffa-3b95-4558-853a-d1c286828124

import Mathlib
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_a9.hex_ac.Def_Kyprianou_Ch07_DriftOscillationObservables
import Definitions.hex_ec.hex_58.Def_Kyprianou_Ch07_LevyMeanAndTailTests
import Definitions.hex_0e.hex_b8.Def_Kyprianou_Ch07_LevyTailTestsV2
import Definitions.hex_b9.hex_82.Def_Kyprianou_Ch07_EricksonIIDCriteria
import Theorems.hex_80.hex_b9.Thm_levyEricksonLargeJumpModelV2
import Theorems.hex_e7.hex_bf.Thm_largeJumpRatioFinitenessBothSignsV2
import Theorems.hex_ca.hex_57.Thm_iidEricksonSymmetricCriteriaV2
import Theorems.hex_02.hex_44.Thm_levyTrichotomyThroughNormalizedJumpModelV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false


open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch07
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hUndefined : HasUndefinedLevyMean P X)
    (hUpper : IIDMarkEricksonUpperCriterion)
    (hDown : IIDMarkEricksonDownCriterion) :
    (negativeDriftTailTestV2 Pi < ⊤ → DriftsToNegInfinity P X) ∧
    (positiveDriftTailTestV2 Pi < ⊤ → DriftsToPosInfinity P X) ∧
    (negativeDriftTailTestV2 Pi = ⊤ → positiveDriftTailTestV2 Pi = ⊤ →
      OscillatesAtInfinity P X) := by
  let C := {z : Real | 1 ≤ |z|}
  let M := Pi.restrict C
  let F := (M univ)⁻¹ • M
  have hC : MeasurableSet C := measurableSet_le measurable_const measurable_id.abs
  have hMass : Pi C < ⊤ := by
    have hcomp : Pi C ≤ ∫⁻ x : Real, ENNReal.ofReal (min 1 (x ^ 2)) ∂ Pi := by
      calc
        Pi C = ∫⁻ _ : Real in C,(1:ENNReal) ∂ Pi := by
          rw [lintegral_const,one_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter]
        _ = ∫⁻ x : Real,C.indicator (fun _ => (1:ENNReal)) x ∂ Pi :=
          (lintegral_indicator hC (fun _ : Real => (1:ENNReal))).symm
        _ ≤ _ := by
          apply lintegral_mono
          intro x
          by_cases hx : x ∈ C
          · have ha : 1 ≤ |x| := hx
            have hx2 : 1 ≤ x ^ 2 := by
              rw [← sq_abs]
              nlinarith [mul_nonneg (sub_nonneg.mpr ha) (by positivity : 0 ≤ |x|+1)]
            change C.indicator (fun _ => (1:ENNReal)) x ≤ ENNReal.ofReal (min 1 (x^2))
            rw [Set.indicator_of_mem hx,min_eq_left hx2,ENNReal.ofReal_one]
          · rw [Set.indicator_of_notMem hx]
            exact bot_le
    exact hcomp.trans_lt hTriplet.2.1
  obtain ⟨Xi,hmXi,Q,hQ,Y,W,hXm,hYm,hXrc,hYrc,hLaw,hWm,hWi,hWid,hWF,hWU,hModel⟩ :=
    levyEricksonLargeJumpModelV2 P X b sigma2 Pi hX hTriplet hUndefined
  letI : MeasurableSpace Xi := hmXi
  letI : IsProbabilityMeasure Q := hQ
  change Q.map (W 0) = F at hWF
  have hFU : HasUndefinedIIDMarkMean F := hWF ▸ hWU
  have hRatio := largeJumpRatioFinitenessBothSignsV2 Pi hMass hFU
  change (iidPositiveRatioTest F < ⊤ ↔ negativeDriftTailTestV2 Pi < ⊤) ∧
    (iidNegativeRatioTest F < ⊤ ↔ positiveDriftTailTestV2 Pi < ⊤) at hRatio
  have hIID := iidEricksonSymmetricCriteriaV2 hUpper hDown Q W hWm hWi hWid hWU
  dsimp only at hIID
  rw [hWF] at hIID
  have hContinuous := levyTrichotomyThroughNormalizedJumpModelV2 P Q X Y hXm hYm hXrc hYrc hLaw
    (iidMarkAverage W) hModel
  exact ⟨fun hn => hContinuous.1 (hIID.1 (hRatio.1.mpr hn)),
    fun hp => hContinuous.2.1 (hIID.2.1 (hRatio.2.mpr hp)),fun hn hp => by
      have hnf : iidPositiveRatioTest F = ⊤ := by
        rcases lt_or_eq_of_le (show iidPositiveRatioTest F ≤ ⊤ from le_top) with hf|he
        · exact False.elim ((hRatio.1.mp hf).ne hn)
        · exact he
      have hpf : iidNegativeRatioTest F = ⊤ := by
        rcases lt_or_eq_of_le (show iidNegativeRatioTest F ≤ ⊤ from le_top) with hf|he
        · exact False.elim ((hRatio.2.mp hf).ne hp)
        · exact he
      exact hContinuous.2.2 (hIID.2.2 hnf hpf)⟩

