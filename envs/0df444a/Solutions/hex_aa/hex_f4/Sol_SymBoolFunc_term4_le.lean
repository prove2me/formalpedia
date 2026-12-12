-- Prove2me | solution 1 for SymBoolFunc.term4_le
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:49:10.443076+00:00
-- url     : https://prove2.me/submissions/c0eefaa2-688a-4596-ab9f-32102b20339a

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

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

variable {W : WorkingBlock C} {η : ℝ}

theorem pow_le_exp_nat_mul {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ Real.exp b) (k : ℕ) :
    a ^ k ≤ Real.exp (k * b) := by
  rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ ha hab k

theorem exp_ge_of_d9 {k : ℕ} : (2.718 : ℝ) ^ k ≤ Real.exp k := by
  have h := Real.exp_one_gt_d9
  have : Real.exp k = Real.exp 1 ^ k := by rw [← Real.exp_nat_mul, mul_one]
  rw [this]; exact pow_le_pow_left₀ (by norm_num) (by linarith) k

theorem nine_le_exp_three : (9 : ℝ) ≤ Real.exp 3 := by
  have := exp_ge_of_d9 (k := 3); push_cast at this; nlinarith

theorem eight_le_exp_three : (8 : ℝ) ≤ Real.exp 3 := by linarith [nine_le_exp_three]

theorem four_le_exp_two : (4 : ℝ) ≤ Real.exp 2 := by
  have := exp_ge_of_d9 (k := 2); push_cast at this; nlinarith

/-- `x + c ≤ e^x/K`-type growth: for `x ≥ 100`, `K (x + c) ≤ e^x` when `K (x + c) ≤ x²/2`. -/
theorem le_exp_of_quadratic {x y : ℝ} (hx : 0 ≤ x) (h : y ≤ x ^ 2 / 2) : y ≤ Real.exp x := by
  have := Real.quadratic_le_exp_of_nonneg hx; linarith

theorem three_exp_le {a b c : ℝ} (ha : a ≤ -8) (hb : b ≤ -8) (hc : c ≤ -8) :
    4 * Real.exp a + 4 * Real.exp b + 4 * Real.exp c ≤ Real.exp (-4) := by
  have h4 := four_le_exp_two
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith
  have e1 : 4 * Real.exp a ≤ Real.exp (-6) := by
    calc 4 * Real.exp a ≤ Real.exp 2 * Real.exp (-8) := by gcongr
      _ = Real.exp (-6) := by rw [← Real.exp_add]; norm_num
  have e2 : 4 * Real.exp b ≤ Real.exp (-6) := by
    calc 4 * Real.exp b ≤ Real.exp 2 * Real.exp (-8) := by gcongr
      _ = Real.exp (-6) := by rw [← Real.exp_add]; norm_num
  have e3 : 4 * Real.exp c ≤ Real.exp (-6) := by
    calc 4 * Real.exp c ≤ Real.exp 2 * Real.exp (-8) := by gcongr
      _ = Real.exp (-6) := by rw [← Real.exp_add]; norm_num
  calc 4 * Real.exp a + 4 * Real.exp b + 4 * Real.exp c ≤ 3 * Real.exp (-6) := by linarith
    _ ≤ Real.exp 2 * Real.exp (-6) := by gcongr
    _ = Real.exp (-4) := by rw [← Real.exp_add]; norm_num

/-- The opposite end (Step 4) is at most `e^{-4}`. -/
theorem term4_le__sol {m : ℕ} {ℓ Ch H₀ Sg L M0 n u Sr1 Sr2 : ℝ} (hm1 : 1 ≤ m) (hM00 : 0 ≤ M0)
    (hM0 : M0 ≤ Real.exp (Ch * ℓ + m * L + 105 * m)) (hSg : Sg = m * Real.exp L) (hL : 200 ≤ L)
    (hmH : (Ch + 3) * ℓ + H₀ + 8 ≤ m) (hℓ : 0 ≤ ℓ) (_hn0 : 0 ≤ n)
    (hn1 : n + 1 ≤ Real.exp ℓ) (hu4 : u ^ 2 / (4 * n) = Sg / 4)
    (hS50 : 50 * n * (u / n) ^ 2 = 50 * Sg)
    (hSr10 : 0 ≤ Sr1) (hSr1 : Sr1 ≤ Real.exp (H₀ + ℓ)) (hSr20 : 0 ≤ Sr2)
    (hSr2 : Sr2 ≤ Real.exp (H₀ + ℓ)) :
    (n + 1) * (M0 * ((((2 * m : ℕ) : ℝ) / (u ^ 2 / (4 * n))) ^ (2 * m) +
      Real.exp (-(u ^ 2 / (4 * n))) + Real.exp (-(50 * n * (u / n) ^ 2)))) * (Sr1 + Sr2) ≤
      Real.exp (-4) := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hSgpos : 0 < Sg := by rw [hSg]; positivity
  have hX : (n + 1) * (Sr1 + Sr2) ≤ 2 * Real.exp (H₀ + 2 * ℓ) := by
    calc (n + 1) * (Sr1 + Sr2) ≤ Real.exp ℓ * (2 * Real.exp (H₀ + ℓ)) := by
          gcongr; linarith
      _ = 2 * Real.exp (H₀ + 2 * ℓ) := by rw [mul_left_comm, ← Real.exp_add]; ring_nf
  have hpow : (((2 * m : ℕ) : ℝ) / (u ^ 2 / (4 * n))) ^ (2 * m) ≤ Real.exp (6 * m - 2 * m * L) := by
    rw [hu4]
    have h8 : ((2 * m : ℕ) : ℝ) / (Sg / 4) = 8 * Real.exp (-L) := by
      rw [hSg, Real.exp_neg]; push_cast; field_simp; ring
    rw [h8]
    have h8' : 8 * Real.exp (-L) ≤ Real.exp (3 - L) := by
      rw [sub_eq_add_neg, Real.exp_add]; gcongr; exact eight_le_exp_three
    refine (pow_le_exp_nat_mul (by positivity) h8' _).trans (Real.exp_le_exp.mpr ?_)
    push_cast; nlinarith
  have hgrow1 : (m : ℝ) * (L + 106) ≤ Sg / 4 := by
    have : 4 * (L + 106) ≤ Real.exp L := le_exp_of_quadratic (by linarith) (by nlinarith)
    rw [hSg]; nlinarith
  have hgrow2 : (m : ℝ) * (L + 106) ≤ 50 * Sg := by linarith
  have hpos : 0 ≤ (((2 * m : ℕ) : ℝ) / (u ^ 2 / (4 * n))) ^ (2 * m) := by
    rw [hu4]; positivity
  calc (n + 1) * (M0 * ((((2 * m : ℕ) : ℝ) / (u ^ 2 / (4 * n))) ^ (2 * m) +
        Real.exp (-(u ^ 2 / (4 * n))) + Real.exp (-(50 * n * (u / n) ^ 2)))) * (Sr1 + Sr2)
      = (n + 1) * (Sr1 + Sr2) * (M0 * ((((2 * m : ℕ) : ℝ) / (u ^ 2 / (4 * n))) ^ (2 * m) +
        Real.exp (-(u ^ 2 / (4 * n))) + Real.exp (-(50 * n * (u / n) ^ 2)))) := by ring
    _ ≤ 2 * Real.exp (H₀ + 2 * ℓ) * (Real.exp (Ch * ℓ + m * L + 105 * m) *
        (Real.exp (6 * m - 2 * m * L) + Real.exp (-(Sg / 4)) + Real.exp (-(50 * Sg)))) := by
        rw [hu4, hS50] at *
        gcongr
    _ = 4 * (Real.exp (H₀ + 2 * ℓ + (Ch * ℓ + m * L + 105 * m) + (6 * m - 2 * m * L)) / 2) +
        4 * (Real.exp (H₀ + 2 * ℓ + (Ch * ℓ + m * L + 105 * m) + -(Sg / 4)) / 2) +
        4 * (Real.exp (H₀ + 2 * ℓ + (Ch * ℓ + m * L + 105 * m) + -(50 * Sg)) / 2) := by
        simp only [Real.exp_add]; ring
    _ ≤ 4 * Real.exp (H₀ + 2 * ℓ + (Ch * ℓ + m * L + 105 * m) + (6 * m - 2 * m * L)) +
        4 * Real.exp (H₀ + 2 * ℓ + (Ch * ℓ + m * L + 105 * m) + -(Sg / 4)) +
        4 * Real.exp (H₀ + 2 * ℓ + (Ch * ℓ + m * L + 105 * m) + -(50 * Sg)) := by
        have := Real.exp_pos (H₀ + 2 * ℓ + (Ch * ℓ + m * L + 105 * m) + (6 * m - 2 * m * L))
        have := Real.exp_pos (H₀ + 2 * ℓ + (Ch * ℓ + m * L + 105 * m) + -(Sg / 4))
        have := Real.exp_pos (H₀ + 2 * ℓ + (Ch * ℓ + m * L + 105 * m) + -(50 * Sg))
        linarith
    _ ≤ Real.exp (-4) := by
        have hmL : 200 * (m : ℝ) ≤ m * L := by nlinarith
        exact three_exp_le (by linarith) (by linarith) (by linarith)

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.term4_le__sol := @SymBoolFunc.term4_le__sol
