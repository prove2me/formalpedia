-- Prove2me | solution 1 for SymBoolFunc.predEnvelope_le_kappa
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:48:59.556018+00:00
-- url     : https://prove2.me/submissions/5326512b-1749-4727-a218-4415b5276ad6

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

/-- The prediction envelope at rate `κ/2`: for `0 ≤ η ≤ κ/8`,
`G(b) ≤ V √(2a/κ) e^{h + 16h/κ + κ/4} e^{κ b/2}`. -/
theorem predEnvelope_le_kappa__sol {V a h η κ : ℝ} (hV : 0 ≤ V) (ha : 0 ≤ a) (hh : 0 < h)
    (hκ : 0 < κ) (hηκ : η ≤ κ / 8) (b : ℕ) :
    predEnvelope V a h η b ≤
      V * Real.sqrt (2 * a / κ) * Real.exp (h + 16 * h / κ + κ / 4) * Real.exp (κ * b / 2) := by
  unfold predEnvelope
  have hb0 := Nat.cast_nonneg (α := ℝ) b
  -- `√(b+1) ≤ √(2/κ) e^{κ(b+1)/4}`
  have hsq : Real.sqrt (a * (b + 1)) ≤ Real.sqrt (2 * a / κ) * Real.exp (κ * (b + 1) / 4) := by
    have h1 : (b + 1 : ℝ) ≤ 2 / κ * Real.exp (κ * (b + 1) / 2) := by
      have := Real.add_one_le_exp (κ * (b + 1) / 2)
      have h2 : κ * (b + 1) / 2 ≤ Real.exp (κ * (b + 1) / 2) := by linarith
      calc (b + 1 : ℝ) = 2 / κ * (κ * (b + 1) / 2) := by field_simp
        _ ≤ _ := by gcongr
    have he : Real.exp (κ * (b + 1) / 2) = Real.exp (κ * (b + 1) / 4) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h3 : a * (b + 1) ≤ (Real.sqrt (2 * a / κ) * Real.exp (κ * (b + 1) / 4)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← he]
      calc a * (b + 1) ≤ a * (2 / κ * Real.exp (κ * (b + 1) / 2)) :=
            mul_le_mul_of_nonneg_left h1 ha
        _ = _ := by ring
    calc Real.sqrt (a * (b + 1)) ≤
          Real.sqrt ((Real.sqrt (2 * a / κ) * Real.exp (κ * (b + 1) / 4)) ^ 2) :=
          Real.sqrt_le_sqrt h3
      _ = _ := Real.sqrt_sq (by positivity)
  -- `2√(2hb) ≤ κb/8 + 16h/κ`
  have hamgm : 2 * Real.sqrt (2 * h * b) ≤ κ * b / 8 + 16 * h / κ := by
    have h1 : (2 * Real.sqrt (2 * h * b)) ^ 2 = 8 * h * b := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have h2 : 8 * h * b ≤ (κ * b / 8 + 16 * h / κ) ^ 2 := by
      have e : 4 * (κ * b / 8) * (16 * h / κ) = 8 * h * b := by field_simp; ring
      nlinarith [sq_nonneg (κ * b / 8 - 16 * h / κ)]
    rw [← h1] at h2
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h2
  have hexp : Real.exp (h + η * b + 2 * Real.sqrt (2 * h * b)) ≤
      Real.exp (h + 16 * h / κ) * Real.exp (κ * b / 4) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have : η * b ≤ κ / 8 * b := mul_le_mul_of_nonneg_right hηκ hb0
    linarith
  calc V * Real.sqrt (a * (b + 1)) * Real.exp (h + η * b + 2 * Real.sqrt (2 * h * b)) ≤
      V * (Real.sqrt (2 * a / κ) * Real.exp (κ * (b + 1) / 4)) *
        (Real.exp (h + 16 * h / κ) * Real.exp (κ * b / 4)) := by gcongr
    _ = _ := by
        rw [show κ * (b + 1) / 4 = κ / 4 + κ * b / 4 by ring, Real.exp_add (κ / 4),
          show (κ * b / 2 : ℝ) = κ * b / 4 + κ * b / 4 by ring, Real.exp_add (κ * b / 4),
          show h + 16 * h / κ + κ / 4 = (h + 16 * h / κ) + κ / 4 by ring,
          Real.exp_add (h + 16 * h / κ)]
        ring

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.predEnvelope_le_kappa__sol := @SymBoolFunc.predEnvelope_le_kappa__sol
