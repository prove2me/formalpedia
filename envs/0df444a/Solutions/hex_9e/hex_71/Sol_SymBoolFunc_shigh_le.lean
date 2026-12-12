-- Prove2me | solution 1 for SymBoolFunc.shigh_le
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:49:08.681054+00:00
-- url     : https://prove2.me/submissions/08d7d6f4-2431-457e-9ef5-41d83b4a5fd8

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

/-- The defects strictly between `t` and `n̄`, weighted by `q_t^{-(k-t)}`. -/
theorem shigh_le__sol (W : WorkingBlock C) {E : ℤ → ℂ} {H₀ : ℝ}
    (hEc1 : ∀ s : ℕ, 1 ≤ s → s < W.u →
      ‖E ((n : ℤ) - W.t - s)‖ ≤ Real.exp (H₀ - 64 * W.kappa * s))
    (hqinv : W.qt⁻¹ ≤ Real.exp (2.01 * W.kappa)) (hq0 : 0 < W.qt) :
    ∑ k ∈ Ioc W.t (n / 2), W.qt⁻¹ ^ (k - W.t) * ‖E k‖ ≤ n * Real.exp H₀ := by
  have h2t := W.two_t_lt
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hκ0 : 0 ≤ W.kappa := by rw [WorkingBlock.kappa]; positivity
  have hWu : W.u = n - 2 * W.t := rfl
  have huR' : (W.u : ℝ) = n - 2 * W.t := by
    rw [hWu]; push_cast [Nat.cast_sub h2t.le]; ring
  have hSg : W.bigS = W.kappa * W.u := by
    rw [WorkingBlock.bigS, WorkingBlock.kappa]; ring
  have hSg0 : 0 ≤ W.bigS := by rw [WorkingBlock.bigS]; positivity
  have hterm : ∀ k ∈ Ioc W.t (n / 2), W.qt⁻¹ ^ (k - W.t) * ‖E k‖ ≤ Real.exp H₀ := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := mem_Ioc.mp hk
    have hk3 : k < n - W.t := by omega
    have hkt : ((k - W.t : ℕ) : ℝ) ≤ W.u / 2 := by
      rw [Nat.cast_sub hk1.le]
      have h1 : (k : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hk2
      have h2 : ((n / 2 : ℕ) : ℝ) ≤ n / 2 := Nat.cast_div_le
      linarith
    have hpow : W.qt⁻¹ ^ (k - W.t) ≤ Real.exp (1.005 * W.bigS) := by
      calc W.qt⁻¹ ^ (k - W.t) ≤ Real.exp (2.01 * W.kappa) ^ (k - W.t) :=
            pow_le_pow_left₀ (inv_pos.mpr hq0).le hqinv _
        _ = Real.exp (2.01 * W.kappa * (k - W.t : ℕ)) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ Real.exp (1.005 * W.bigS) := by rw [Real.exp_le_exp, hSg]; nlinarith
    have hE := hEc1 (n - W.t - k) (by omega) (by rw [hWu]; omega)
    rw [show ((n : ℤ) - W.t - ((n - W.t - k : ℕ) : ℤ)) = k by
      push_cast [Nat.cast_sub (show W.t ≤ n by omega), Nat.cast_sub hk3.le]; ring] at hE
    have hE' : ‖E k‖ ≤ Real.exp (H₀ - 32 * W.bigS) := by
      refine hE.trans (Real.exp_le_exp.mpr ?_)
      have : (W.u : ℝ) / 2 ≤ ((n - W.t - k : ℕ) : ℝ) := by
        rw [Nat.cast_sub hk3.le, Nat.cast_sub (show W.t ≤ n by omega)]
        have h1 : (k : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hk2
        have h2 : ((n / 2 : ℕ) : ℝ) ≤ n / 2 := Nat.cast_div_le
        linarith
      rw [hSg]; nlinarith
    calc W.qt⁻¹ ^ (k - W.t) * ‖E k‖ ≤ Real.exp (1.005 * W.bigS) * Real.exp (H₀ - 32 * W.bigS) :=
          mul_le_mul hpow hE' (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (H₀ - 30.995 * W.bigS) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp H₀ := Real.exp_le_exp.mpr (by linarith)
  calc ∑ k ∈ Ioc W.t (n / 2), W.qt⁻¹ ^ (k - W.t) * ‖E k‖ ≤ ∑ k ∈ Ioc W.t (n / 2), Real.exp H₀ :=
        sum_le_sum hterm
    _ = ((n / 2 - W.t : ℕ) : ℝ) * Real.exp H₀ := by rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]
    _ ≤ n * Real.exp H₀ := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        exact_mod_cast (by omega : n / 2 - W.t ≤ n)

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.shigh_le__sol := @SymBoolFunc.shigh_le__sol
