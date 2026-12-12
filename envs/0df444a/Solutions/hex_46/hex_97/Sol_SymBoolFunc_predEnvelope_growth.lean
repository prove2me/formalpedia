-- Prove2me | solution 1 for SymBoolFunc.predEnvelope_growth
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:48:59.067824+00:00
-- url     : https://prove2.me/submissions/75a199e4-cdb0-4e29-827b-01b5db8422dc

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
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation

section

namespace SymBoolFunc

open Polynomial Finset
open scoped ComplexConjugate

/-- The growth of the envelope: for `b₀ + 1 ≥ 8/σ` and `η ≤ σ/32`,
`G(b₀ + j) ≤ V √(a(b₀+1)) exp(h + ηb₀ + σb₀/16 + 32h/σ) e^{5σj/32}`. -/
theorem predEnvelope_growth__sol {V a h η σ : ℝ} (hV : 0 ≤ V) (ha : 0 ≤ a) (hh : 0 < h)
    (hσ : 0 < σ) (hησ : η ≤ σ / 32) {b₀ : ℕ} (hb₀ : 8 ≤ σ * (b₀ + 1)) (j : ℕ) :
    predEnvelope V a h η (b₀ + j) ≤
      V * Real.sqrt (a * (b₀ + 1)) * Real.exp (h + η * b₀ + σ * b₀ / 16 + 32 * h / σ) *
        Real.exp (5 * σ * j / 32) := by
  unfold predEnvelope
  push_cast
  have hb1 : (0 : ℝ) < b₀ + 1 := by positivity
  -- the square root
  have hsq : Real.sqrt (a * (b₀ + j + 1)) ≤ Real.sqrt (a * (b₀ + 1)) * Real.exp (σ * j / 16) := by
    have h1 : (b₀ + j + 1 : ℝ) ≤ (b₀ + 1) * Real.exp (σ * j / 8) := by
      have h2 : (j : ℝ) / (b₀ + 1) ≤ σ * j / 8 := by
        rw [div_le_iff₀ hb1]
        have := Nat.cast_nonneg (α := ℝ) j
        nlinarith
      have h3 := Real.add_one_le_exp ((j : ℝ) / (b₀ + 1))
      calc (b₀ + j + 1 : ℝ) = (b₀ + 1) * ((j : ℝ) / (b₀ + 1) + 1) := by field_simp; ring
        _ ≤ (b₀ + 1) * Real.exp ((j : ℝ) / (b₀ + 1)) := by gcongr
        _ ≤ _ := by gcongr
    have he : Real.exp (σ * j / 8) = Real.exp (σ * j / 16) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h4 : a * (b₀ + j + 1) ≤ (Real.sqrt (a * (b₀ + 1)) * Real.exp (σ * j / 16)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← he, mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 ha
    calc Real.sqrt (a * (b₀ + j + 1)) ≤
          Real.sqrt ((Real.sqrt (a * (b₀ + 1)) * Real.exp (σ * j / 16)) ^ 2) :=
          Real.sqrt_le_sqrt h4
      _ = _ := Real.sqrt_sq (by positivity)
  -- the exponent
  have hamgm : 2 * Real.sqrt (2 * h * (b₀ + j)) ≤ σ * (b₀ + j) / 16 + 32 * h / σ := by
    have hx : 0 ≤ σ * (b₀ + j) / 16 := by positivity
    have hy : 0 < 32 * h / σ := by positivity
    have h1 : (2 * Real.sqrt (2 * h * (b₀ + j))) ^ 2 = 8 * h * (b₀ + j) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have h2 : 8 * h * (b₀ + j) ≤ (σ * (b₀ + j) / 16 + 32 * h / σ) ^ 2 := by
      have e : 4 * (σ * (b₀ + j) / 16) * (32 * h / σ) = 8 * h * (b₀ + j) := by
        field_simp; ring
      nlinarith [sq_nonneg (σ * (b₀ + j) / 16 - 32 * h / σ)]
    rw [← h1] at h2
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h2
  have hexp : Real.exp (h + η * (b₀ + j) + 2 * Real.sqrt (2 * h * (b₀ + j))) ≤
      Real.exp (h + η * b₀ + σ * b₀ / 16 + 32 * h / σ) * Real.exp (3 * σ * j / 32) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have : η * j ≤ σ / 32 * j := mul_le_mul_of_nonneg_right hησ (Nat.cast_nonneg _)
    nlinarith
  calc V * Real.sqrt (a * (b₀ + j + 1)) *
        Real.exp (h + η * (b₀ + j) + 2 * Real.sqrt (2 * h * (b₀ + j))) ≤
      V * (Real.sqrt (a * (b₀ + 1)) * Real.exp (σ * j / 16)) *
        (Real.exp (h + η * b₀ + σ * b₀ / 16 + 32 * h / σ) * Real.exp (3 * σ * j / 32)) := by
        gcongr
    _ = _ := by
        rw [show (5 * σ * j / 32 : ℝ) = σ * j / 16 + 3 * σ * j / 32 by ring,
          Real.exp_add (σ * j / 16) (3 * σ * j / 32)]
        ring

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.predEnvelope_growth__sol := @SymBoolFunc.predEnvelope_growth__sol
