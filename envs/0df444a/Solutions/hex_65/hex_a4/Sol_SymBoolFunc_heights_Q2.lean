-- Prove2me | solution 1 for SymBoolFunc.heights_Q2
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:49:01.882133+00:00
-- url     : https://prove2.me/submissions/cdb1057a-13ae-4bb7-8864-51270dc9c23c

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

theorem cEta_pos : 0 < cEta := by
  unfold cEta; have := cOne_pos; positivity

theorem hgtCK_pos : 0 < hgtCK := by
  unfold hgtCK; have := standingConsts.CT_pos; have := cOne_pos; have := cEta_pos; positivity

theorem hgtC1_ge : 40 / cOne ≤ hgtC1 := by
  have hc1 := cOne_pos
  have h1 : 0 ≤ Real.log (4 * CDeg) := Real.log_nonneg (by have := one_le_CDeg; linarith)
  have h2 := standingConsts.Ch_pos
  have h3 := hgtCK_pos
  unfold hgtC1
  have : (Real.log (4 * CDeg) + 10 + standingConsts.Ch) * (4 / cOne) ≥ 10 * (4 / cOne) := by
    gcongr; linarith
  have h4 : 0 ≤ 2 * standingConsts.Ch / cOne := by positivity
  linarith [show 10 * (4 / cOne) = 40 / cOne by ring]

theorem sqrt_le_self_add_one {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ≤ x + 1 := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith

theorem heights_Q2__sol {M ℓ L V h κ w : ℝ} {dA : ℕ} (hℓ1 : 1 < ℓ) (hMℓ : M ≤ Real.exp ℓ)
    (hM : 2 ≤ M) (hLℓ : cOne * ℓ / 4 ≤ L) (hL : L = M * ℓ / w) (hw : 1 ≤ w)
    (hV : V ≤ Real.exp (hgtC1 * L)) (hdA : (dA : ℝ) ≤ 2 * CDeg * M ^ 2 * ℓ)
    (hκ : cOne * w / (4 * M) ≤ κ) (hκ1 : κ ≤ 1) (hhC : h ≤ standingConsts.Ch * ℓ) :
    Real.exp ℓ + V * Real.sqrt (2 * dA / κ) * Real.exp (h + 16 * h / κ + κ / 4) *
      Real.exp (κ / 2) ≤ Real.exp ((hgtC3 + 4 / cOne) * L) := by
  have hc1 := cOne_pos
  have hCD := one_le_CDeg
  have hCh := standingConsts.Ch_pos
  have hκ0 : 0 < κ := lt_of_lt_of_le (by positivity) hκ
  have hL1 : 1 ≤ 4 / cOne * L := by rw [div_mul_eq_mul_div, le_div_iff₀ hc1]; nlinarith
  have hℓL : ℓ ≤ 4 / cOne * L := by rw [div_mul_eq_mul_div, le_div_iff₀ hc1]; linarith
  have hL0 : 0 ≤ L := le_trans (by positivity) hLℓ
  have hℓe : ℓ ≤ Real.exp ℓ := by linarith [Real.add_one_le_exp ℓ]
  have hinvκ : 1 / κ ≤ 4 / cOne * M := by
    rw [div_le_iff₀ hκ0]
    have : 1 ≤ 4 / cOne * M * (cOne * w / (4 * M)) := by
      rw [show 4 / cOne * M * (cOne * w / (4 * M)) = w by field_simp]; exact hw
    nlinarith [mul_le_mul_of_nonneg_left hκ (by positivity : (0 : ℝ) ≤ 4 / cOne * M)]
  have hsq : Real.sqrt (2 * dA / κ) ≤ (16 * CDeg / cOne + 1) * Real.exp (4 * ℓ) := by
    have hM3 : M ^ 3 * ℓ ≤ Real.exp (4 * ℓ) := by
      have e4 : Real.exp (4 * ℓ) = Real.exp ℓ ^ 3 * Real.exp ℓ := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
      rw [e4]; gcongr
    have he1 : 1 ≤ Real.exp (4 * ℓ) := Real.one_le_exp (by linarith)
    have h1 : 2 * (dA : ℝ) / κ ≤ 16 * CDeg / cOne * Real.exp (4 * ℓ) := by
      calc 2 * (dA : ℝ) / κ = 2 * dA * (1 / κ) := by ring
        _ ≤ 2 * (2 * CDeg * M ^ 2 * ℓ) * (4 / cOne * M) := by gcongr
        _ = 16 * CDeg / cOne * (M ^ 3 * ℓ) := by ring
        _ ≤ _ := by gcongr
    calc Real.sqrt (2 * dA / κ) ≤ 2 * dA / κ + 1 := sqrt_le_self_add_one (by positivity)
      _ ≤ 16 * CDeg / cOne * Real.exp (4 * ℓ) + Real.exp (4 * ℓ) := by linarith
      _ = _ := by ring
  have hinvκ' : 1 / κ ≤ 4 * M / (cOne * w) := by
    rw [div_le_div_iff₀ hκ0 (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hκ
    linarith
  have h16 : 16 * h / κ ≤ 64 * standingConsts.Ch / cOne * L := by
    calc 16 * h / κ = 16 * h * (1 / κ) := by ring
      _ ≤ 16 * (standingConsts.Ch * ℓ) * (4 * M / (cOne * w)) := by gcongr
      _ = 64 * standingConsts.Ch / cOne * L := by rw [hL]; field_simp; norm_num
  have hκ34 : κ / 4 + κ / 2 ≤ 1 := by linarith
  have hQ : V * Real.sqrt (2 * dA / κ) * Real.exp (h + 16 * h / κ + κ / 4) * Real.exp (κ / 2) ≤
      Real.exp (hgtC3 * L) := by
    calc V * Real.sqrt (2 * dA / κ) * Real.exp (h + 16 * h / κ + κ / 4) * Real.exp (κ / 2) =
        V * Real.sqrt (2 * dA / κ) * Real.exp (h + 16 * h / κ + (κ / 4 + κ / 2)) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (hgtC1 * L) * ((16 * CDeg / cOne + 1) * Real.exp (4 * ℓ)) *
          Real.exp (standingConsts.Ch * ℓ + 64 * standingConsts.Ch / cOne * L + 1) := by
          gcongr
      _ = Real.exp (hgtC1 * L + Real.log (16 * CDeg / cOne + 1) + 4 * ℓ +
          (standingConsts.Ch * ℓ + 64 * standingConsts.Ch / cOne * L + 1)) := by
          simp only [Real.exp_add, Real.exp_log (by positivity : (0 : ℝ) < 16 * CDeg / cOne + 1)]
          ring
      _ ≤ Real.exp (hgtC3 * L) := by
          apply Real.exp_le_exp.mpr
          have hlog : 0 ≤ Real.log (16 * CDeg / cOne + 1) := Real.log_nonneg (by
            have : 0 ≤ 16 * CDeg / cOne := by positivity
            linarith)
          have h1 := mul_le_mul_of_nonneg_left hL1 hlog
          have h2 := mul_le_mul_of_nonneg_left hℓL hCh.le
          unfold hgtC3
          nlinarith
  have hℓC : ℓ ≤ hgtC3 * L := by
    have h1 := hgtC1_ge
    have h2 : 0 ≤ (Real.log (16 * CDeg / cOne + 1) + 5 + standingConsts.Ch) * (4 / cOne) :=
      by have : 0 ≤ Real.log (16 * CDeg / cOne + 1) := Real.log_nonneg (by
            have : 0 ≤ 16 * CDeg / cOne := by positivity
            linarith)
         positivity
    have h3 : 0 ≤ 64 * standingConsts.Ch / cOne := by positivity
    have h4 : 4 / cOne * L ≤ hgtC3 * L := by
      apply mul_le_mul_of_nonneg_right _ hL0
      unfold hgtC3
      have : 4 / cOne ≤ 40 / cOne := by gcongr; norm_num
      linarith
    linarith
  calc Real.exp ℓ + V * Real.sqrt (2 * dA / κ) * Real.exp (h + 16 * h / κ + κ / 4) *
        Real.exp (κ / 2) ≤ Real.exp (hgtC3 * L) + Real.exp (hgtC3 * L) := by
        gcongr
    _ = 2 * Real.exp (hgtC3 * L) := by ring
    _ ≤ Real.exp 1 * Real.exp (hgtC3 * L) := by
        gcongr; have := Real.add_one_le_exp (1 : ℝ); linarith
    _ = Real.exp (1 + hgtC3 * L) := by rw [Real.exp_add]
    _ ≤ Real.exp ((hgtC3 + 4 / cOne) * L) := by
        apply Real.exp_le_exp.mpr; nlinarith

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.heights_Q2__sol := @SymBoolFunc.heights_Q2__sol
