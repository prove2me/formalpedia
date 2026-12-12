-- Prove2me | solution 1 for SymBoolFunc.removed_factor_le
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:51:02.863882+00:00
-- url     : https://prove2.me/submissions/d5b27646-e871-4d35-b441-3949b9e56dfd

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
import Definitions.hex_d4.hex_9b.Def_SymBoolFunc_GeometricTails
import Definitions.hex_07.hex_86.Def_SymBoolFunc_EndpointTest
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays
import Definitions.hex_c4.hex_04.Def_SymBoolFunc_AnnihilatorApprox
import Definitions.hex_b2.hex_1e.Def_SymBoolFunc_FarSector
import Definitions.hex_ae.hex_18.Def_SymBoolFunc_ElementaryEndpointTest
import Definitions.hex_4f.hex_90.Def_SymBoolFunc_EndpointComparison
import Definitions.hex_6c.hex_28.Def_SymBoolFunc_RectangleResidues
import Definitions.hex_b1.hex_b1.Def_SymBoolFunc_RootCountPairing
import Definitions.hex_c4.hex_c8.Def_SymBoolFunc_RootCountFactors
import Theorems.hex_02.hex_91.Thm_SymBoolFunc_norm_one_sub_exp_ge

section

namespace SymBoolFunc

open Complex

open scoped Real

/-- Equation `eq:removed-factor`: the factor of a removed root and its moved pole. -/
theorem removed_factor_le__sol {z' x ζ ζ' : ℂ} {n s : ℝ} (hn : 0 < n) (hz'0 : 0 ≤ z'.re)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hx : ‖x‖ / (2 * n) ≤ s) (hexp : ‖1 + Complex.exp ζ‖ ≤ 2.25)
    (hexp1 : 1 ≤ ‖1 + Complex.exp ζ‖)
    (him : |(ζ - ζ').im| ≤ 3.3) (hδ : 0 < ‖ζ - ζ'‖) (hz' : ‖z'‖ ≤ 5 * ‖ζ - ζ'‖ + 3 * s) :
    ‖(1 - Complex.exp (-z')) / 2 + x / (2 * n) * (1 + Complex.exp (-z'))‖ /
        ‖(1 - Complex.exp (ζ - ζ')) / (1 + Complex.exp ζ)‖ ≤ 30 * (1 + s / ‖ζ - ζ'‖) := by
  set δ := ‖ζ - ζ'‖ with hδdef
  have he1 : ‖Complex.exp (-z')‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]; simp; linarith
  -- the numerator
  have h2' : ‖1 - Complex.exp (-z')‖ ≤ 2 := by
    have := norm_sub_le (1 : ℂ) (Complex.exp (-z')); rw [norm_one] at this; linarith
  have hnum1 : ‖1 - Complex.exp (-z')‖ ≤ min 2 (2 * ‖z'‖) := by
    refine le_min h2' ?_
    by_cases hz1 : ‖z'‖ ≤ 1
    · have := Complex.norm_exp_sub_one_le (x := -z') (by rw [norm_neg]; exact hz1)
      rw [norm_sub_rev, norm_neg] at this
      exact this
    · push Not at hz1
      linarith
  have hnum : ‖(1 - Complex.exp (-z')) / 2 + x / (2 * n) * (1 + Complex.exp (-z'))‖ ≤
      min 1 ‖z'‖ + 2 * s := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, Complex.norm_two, norm_mul]
    have h1 : ‖x / (2 * (n : ℂ))‖ ≤ s := by
      rw [norm_div, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hn]; exact hx
    have h2 : ‖1 + Complex.exp (-z')‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    have h3 : ‖1 - Complex.exp (-z')‖ / 2 ≤ min 1 ‖z'‖ := by
      have := hnum1; rw [div_le_iff₀ (by norm_num)]
      have : min 2 (2 * ‖z'‖) = 2 * min 1 ‖z'‖ := by
        rw [mul_min_of_nonneg _ _ (by norm_num)]; norm_num
      linarith
    nlinarith [norm_nonneg (1 + Complex.exp (-z'))]
  -- the denominator
  have hden : 0.38 * min 1 δ / 2.25 ≤ ‖(1 - Complex.exp (ζ - ζ')) / (1 + Complex.exp ζ)‖ := by
    rw [norm_div]
    have h1 := norm_one_sub_exp_ge him
    have hpos : 0 < ‖1 + Complex.exp ζ‖ := by linarith
    rw [le_div_iff₀ hpos]
    calc 0.38 * min 1 δ / 2.25 * ‖1 + Complex.exp ζ‖ ≤ 0.38 * min 1 δ / 2.25 * 2.25 := by gcongr
      _ = 0.38 * min 1 δ := by ring
      _ ≤ _ := h1
  have hmin0 : 0 < min 1 δ := lt_min one_pos hδ
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hden)]
  refine hnum.trans ?_
  by_cases hδ1 : 1 ≤ δ
  · rw [min_eq_left hδ1] at hden
    have : 30 * (1 + s / δ) * (0.38 * 1 / 2.25) ≤ 30 * (1 + s / δ) *
        ‖(1 - Complex.exp (ζ - ζ')) / (1 + Complex.exp ζ)‖ :=
      mul_le_mul_of_nonneg_left hden (by positivity)
    have h2 : min 1 ‖z'‖ ≤ 1 := min_le_left _ _
    have h3 : 0 ≤ s / δ := by positivity
    nlinarith
  · push Not at hδ1
    rw [min_eq_right hδ1.le] at hden
    have h2 : min 1 ‖z'‖ ≤ 5 * δ + 3 * s := (min_le_right _ _).trans hz'
    have : 30 * (1 + s / δ) * (0.38 * δ / 2.25) ≤ 30 * (1 + s / δ) *
        ‖(1 - Complex.exp (ζ - ζ')) / (1 + Complex.exp ζ)‖ :=
      mul_le_mul_of_nonneg_left hden (by positivity)
    have e : 30 * (1 + s / δ) * (0.38 * δ / 2.25) = 30 * 0.38 / 2.25 * (δ + s) := by
      field_simp
    nlinarith

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.removed_factor_le__sol := @SymBoolFunc.removed_factor_le__sol
