-- Prove2me | solution 1 for KallMayerSLP.SimpleRecourse.lemma_2_12
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:03:49.81408+00:00
-- url     : https://prove2.me/submissions/1dfdbad6-e300-4648-a5fb-2edf1f010b72

import Mathlib
import Definitions.hex_1c.hex_e8.Def_KallMayerSLP_SimpleRecourse_srt
import Definitions.hex_be.hex_89.Def_KallMayerSLP_SimpleRecourse_expectedSRT

open MeasureTheory ProbabilityTheory
set_option autoImplicit false
open MeasureTheory ProbabilityTheory KallMayerSLP.SimpleRecourse

private theorem round5_srt_jensen
    (α β γ : ℝ) (hαβ : 0 ≤ α + β) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ : Integrable (fun ξ => ξ) Q) (z : ℝ) :
    srt α β γ z (∫ ξ, ξ ∂Q) ≤ expectedSRT α β γ Q z := by
  have hu : Integrable (fun ξ => ξ - z) Q := hQ.sub (integrable_const z)
  have hp : Integrable (fun ξ => (ξ-z)⁺) Q := hu.pos_part
  have hn : Integrable (fun ξ => (ξ-z)⁻) Q := hu.neg_part
  let A : ℝ := ∫ ξ, (ξ-z)⁺ ∂Q
  let B : ℝ := ∫ ξ, (ξ-z)⁻ ∂Q
  have hA : 0 ≤ A := integral_nonneg (fun ξ => posPart_nonneg _)
  have hB : 0 ≤ B := integral_nonneg (fun ξ => negPart_nonneg _)
  have hmean : (∫ ξ, ξ ∂Q) - z = A - B := by
    calc
      (∫ ξ, ξ ∂Q) - z = ∫ ξ, ξ-z ∂Q := by
        rw [integral_sub hQ (integrable_const z)]
        simp
      _ = ∫ ξ, (ξ-z)⁺ - (ξ-z)⁻ ∂Q := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun ξ => (posPart_sub_negPart (ξ-z)).symm)
      _ = A - B := integral_sub hp hn
  unfold expectedSRT srt
  rw [integral_add (hp.const_mul α) (hn.const_mul β), integral_const_mul, integral_const_mul]
  change α * ((∫ ξ, ξ ∂Q) - z)⁺ + β * ((∫ ξ, ξ ∂Q) - z)⁻ - γ ≤ α*A + β*B - γ
  rw [hmean]
  rcases le_total A B with hAB | hBA
  · have hdiff : A-B ≤ 0 := sub_nonpos.mpr hAB
    have hnegdiff : 0 ≤ -(A-B) := neg_nonneg.mpr hdiff
    simp only [posPart_def, negPart_def, sup_eq_right.mpr hdiff, sup_eq_left.mpr hnegdiff]
    nlinarith [mul_nonneg hαβ hA]
  · have hdiff : 0 ≤ A-B := sub_nonneg.mpr hBA
    have hnegdiff : -(A-B) ≤ 0 := neg_nonpos.mpr hdiff
    simp only [posPart_def, negPart_def, sup_eq_left.mpr hdiff, sup_eq_right.mpr hnegdiff]
    nlinarith [mul_nonneg hαβ hB]

private theorem round5_esrt_eq_integral
    (α β γ : ℝ) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hQ : Integrable (fun ξ => ξ) Q) (z : ℝ) :
    expectedSRT α β γ Q z = ∫ ξ, srt α β γ z ξ ∂Q := by
  have hu : Integrable (fun ξ => ξ-z) Q := hQ.sub (integrable_const z)
  have hp : Integrable (fun ξ => (ξ-z)⁺) Q := hu.pos_part
  have hn : Integrable (fun ξ => (ξ-z)⁻) Q := hu.neg_part
  unfold expectedSRT srt
  have hnum : Integrable (fun ξ => α * (ξ-z)⁺ + β * (ξ-z)⁻) Q :=
    (hp.const_mul α).add (hn.const_mul β)
  rw [integral_sub hnum (integrable_const γ)]
  simp

theorem solution (α β γ : ℝ) (hαβ : 0 ≤ α + β) (P : Measure ℝ) [IsProbabilityMeasure P]
    (hP : Integrable (fun ξ => ξ) P) (a b : EReal)
    (hI : 0 < P {ξ : ℝ | a < (ξ : EReal) ∧ (ξ : EReal) ≤ b}) (z : ℝ) :
    srt α β γ z (∫ ξ, ξ ∂P[|{ξ : ℝ | a < (ξ : EReal) ∧ (ξ : EReal) ≤ b}]) ≤
        expectedSRT α β γ P[|{ξ : ℝ | a < (ξ : EReal) ∧ (ξ : EReal) ≤ b}] z ∧
      expectedSRT α β γ P[|{ξ : ℝ | a < (ξ : EReal) ∧ (ξ : EReal) ≤ b}] z =
        (P.real {ξ : ℝ | a < (ξ : EReal) ∧ (ξ : EReal) ≤ b})⁻¹ *
          ∫ ξ in {ξ : ℝ | a < (ξ : EReal) ∧ (ξ : EReal) ≤ b}, srt α β γ z ξ ∂P := by
  let I : Set ℝ := {ξ : ℝ | a < (ξ : EReal) ∧ (ξ : EReal) ≤ b}
  have hI0 : P I ≠ 0 := ne_of_gt hI
  letI : IsProbabilityMeasure P[|I] := cond_isProbabilityMeasure hI0
  have hcond : Integrable (fun ξ => ξ) P[|I] := by
    unfold ProbabilityTheory.cond
    exact hP.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hI0)
  refine ⟨round5_srt_jensen α β γ hαβ P[|I] hcond z, ?_⟩
  rw [round5_esrt_eq_integral α β γ P[|I] hcond z]
  change (∫ ξ, srt α β γ z ξ ∂((P I)⁻¹ • P.restrict I)) = _
  rw [integral_smul_measure]
  simp only [ENNReal.toReal_inv, smul_eq_mul, Measure.real, I]
