-- Prove2me | solution 1 for SymBoolFunc.heights_V_bound
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:49:01.352425+00:00
-- url     : https://prove2.me/submissions/d0850cef-d737-4b0e-a3de-a58a0f797f23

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

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem one_le_CDeg : 1 ≤ CDeg := by
  unfold CDeg centralDegreeConstant
  have : 0 ≤ 224 / Real.exp (-(3 / 2 : ℝ)) ^ 2 := by positivity
  linarith

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

theorem cOne_pos : 0 < cOne := by unfold cOne; positivity

/-- `V ≤ e^{C₁ L}` with `L = Mℓ/w`. -/
theorem heights_V_bound__sol {M ℓ L h σ K : ℝ} {dA N : ℕ} (hℓ1 : 1 < ℓ) (hMℓ : M ≤ Real.exp ℓ)
    (hM : 2 ≤ M) (hLℓ : cOne * ℓ / 4 ≤ L) (hdA1 : 1 ≤ dA)
    (hdA : (dA : ℝ) ≤ 2 * CDeg * M ^ 2 * ℓ) (hN : (N : ℝ) + 2 ≤ Real.exp ℓ)
    (hhC : h ≤ standingConsts.Ch * ℓ) (hσ1 : σ ≤ 1)
    (hσN : σ * N ≤ 6 * K + 32 * ℓ + σ) (hσh : 64 * h / σ ≤ 2 * standingConsts.Ch / cOne * L)
    (hK0 : 0 ≤ K) (hK : K ≤ hgtCK * L) :
    separationV (Real.exp ℓ) h dA N σ ≤ Real.exp (hgtC1 * L) := by
  have hc1 := cOne_pos
  have hCD := one_le_CDeg
  have hCh := standingConsts.Ch_pos
  have hℓe : ℓ ≤ Real.exp ℓ := by linarith [Real.add_one_le_exp ℓ]
  have hL1 : 1 ≤ 4 / cOne * L := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc1]; nlinarith
  have hℓL : ℓ ≤ 4 / cOne * L := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc1]; linarith
  -- `√(d_A (N+2)) ≤ 2 C_d e^{4ℓ}`
  have hdA1' : (1 : ℝ) ≤ dA := by exact_mod_cast hdA1
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hsq : Real.sqrt (dA * (N + 2)) ≤ 2 * CDeg * Real.exp (4 * ℓ) := by
    have h1 : (dA : ℝ) * (N + 2) ≤ 2 * CDeg * Real.exp (4 * ℓ) := by
      have hM2 : M ^ 2 ≤ Real.exp ℓ ^ 2 := pow_le_pow_left₀ (by linarith) hMℓ 2
      have e4 : Real.exp (4 * ℓ) = Real.exp ℓ ^ 2 * Real.exp ℓ * Real.exp ℓ := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; push_cast; ring_nf
      rw [e4]
      calc (dA : ℝ) * (N + 2) ≤ (2 * CDeg * M ^ 2 * ℓ) * Real.exp ℓ := by
            apply mul_le_mul hdA hN (by linarith) (by positivity)
        _ ≤ (2 * CDeg * Real.exp ℓ ^ 2 * Real.exp ℓ) * Real.exp ℓ := by gcongr
        _ = _ := by ring
    have h2 : (1 : ℝ) ≤ dA * (N + 2) := by nlinarith
    calc Real.sqrt (dA * (N + 2)) ≤ (dA : ℝ) * (N + 2) := by
          rw [Real.sqrt_le_left (by positivity)]; nlinarith
      _ ≤ _ := h1
  have hexp : σ * (N + 1) / 8 + 64 * h / σ ≤ K + 4 * ℓ + 1 + 2 * standingConsts.Ch / cOne * L := by
    have : σ * (N + 1) ≤ 6 * K + 32 * ℓ + 2 * σ := by nlinarith
    nlinarith
  unfold separationV
  calc 2 * Real.exp ℓ * Real.exp h * Real.sqrt (dA * (N + 2)) *
        Real.exp (σ * (N + 1) / 8 + 64 * h / σ) ≤
      2 * Real.exp ℓ * Real.exp h * (2 * CDeg * Real.exp (4 * ℓ)) *
        Real.exp (K + 4 * ℓ + 1 + 2 * standingConsts.Ch / cOne * L) := by gcongr
    _ = (4 * CDeg) * Real.exp (ℓ + h + 4 * ℓ + (K + 4 * ℓ + 1 +
          2 * standingConsts.Ch / cOne * L)) := by
        simp only [Real.exp_add]; ring
    _ = Real.exp (Real.log (4 * CDeg) + (ℓ + h + 4 * ℓ + (K + 4 * ℓ + 1 +
          2 * standingConsts.Ch / cOne * L))) := by
        rw [Real.exp_add (Real.log (4 * CDeg)), Real.exp_log (by positivity)]
    _ ≤ Real.exp (hgtC1 * L) := by
        apply Real.exp_le_exp.mpr
        have hlog : 0 ≤ Real.log (4 * CDeg) := Real.log_nonneg (by linarith)
        have hL0 : 0 ≤ L := le_trans (by positivity) hLℓ
        have h1 := mul_le_mul_of_nonneg_left hL1 hlog
        have h2 := mul_le_mul_of_nonneg_left hℓL hCh.le
        unfold hgtC1
        nlinarith

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.heights_V_bound__sol := @SymBoolFunc.heights_V_bound__sol
