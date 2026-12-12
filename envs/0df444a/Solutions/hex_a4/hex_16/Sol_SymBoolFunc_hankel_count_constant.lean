-- Prove2me | solution 1 for SymBoolFunc.hankel_count_constant
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:50:50.783256+00:00
-- url     : https://prove2.me/submissions/6faf5dcd-7527-4ac3-ad67-f69da800cae9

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
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Theorems.hex_13.hex_b5.Thm_SymBoolFunc_eventually_scale_comparison

section

namespace SymBoolFunc

open Filter

theorem ellOf_gt_one (n : ℕ) : 1 < ellOf n := by
  rw [ellOf, Real.lt_log_iff_exp_lt (by positivity)]
  have := Real.exp_one_lt_d9
  have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem one_le_CDeg : 1 ≤ CDeg := by
  unfold CDeg centralDegreeConstant
  have : 0 ≤ 224 / Real.exp (-(3 / 2 : ℝ)) ^ 2 := by positivity
  linarith

/-- Corollary `cor:small-component-root-count`, second part (equation `eq:hankel-count`):
`d log(4√d) ≤ C_H M² ℓ²` for an absolute constant `C_H`. -/
theorem hankel_count_constant__sol :
    ∃ CH : ℝ, 0 < CH ∧ ∀ᶠ Λs : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (S : Standing Λs n)
      (C : CentralData S),
      (C.d : ℝ) * Real.log (4 * Real.sqrt C.d) ≤ CH * (scaleM Λs n : ℝ) ^ 2 * ellOf n ^ 2 := by
  have hC1 := one_le_CDeg
  have hL0 : 0 ≤ Real.log CDeg := Real.log_nonneg hC1
  refine ⟨CDeg * (4 + Real.log CDeg), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Λs hΛ
  filter_upwards [eventually_scale_comparison hΛ] with n hsc
  obtain ⟨hM2, h1, _, hΛlo, _, _⟩ := hsc
  intro S C
  have hℓ1 := ellOf_gt_one n
  set d := C.d
  set ℓ := ellOf n
  set M := (scaleM Λs n : ℝ)
  have hM2R : (2 : ℝ) ≤ M := by simp only [M]; exact_mod_cast hM2
  have hd1 : (1 : ℝ) ≤ d := by simp only [d]; exact_mod_cast C.degree_pos
  have hdle : (d : ℝ) ≤ CDeg * M ^ 2 * ℓ := C.degree_le
  have hR1 : 1 ≤ scaleR Λs n := by
    have hℓ0 : ℓ ≠ 0 := by linarith
    have : scaleR Λs n = scaleLam Λs n * ℓ := by
      simp only [scaleLam, ℓ] at hℓ0 ⊢; field_simp
    rw [this]; nlinarith
  have hMn : M ^ 2 ≤ n := by
    have : M ^ 2 ≤ M ^ 3 * scaleR Λs n := by
      have hM2pos : 0 < M ^ 2 := by positivity
      have h3 : M ^ 2 ≤ M ^ 3 := by
        rw [pow_succ]; nlinarith
      calc M ^ 2 ≤ M ^ 3 := h3
        _ = M ^ 3 * 1 := by ring
        _ ≤ M ^ 3 * scaleR Λs n := by gcongr
    linarith
  have hn1 : (1 : ℝ) ≤ n := by nlinarith
  have hlogn : Real.log n ≤ ℓ := Real.log_le_log (by linarith) (by linarith)
  have hlogℓ : Real.log ℓ ≤ ℓ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hlogd : Real.log d ≤ Real.log CDeg + 2 * ℓ := by
    have hdn : (d : ℝ) ≤ CDeg * n * ℓ := by
      calc (d : ℝ) ≤ CDeg * M ^ 2 * ℓ := hdle
        _ ≤ CDeg * n * ℓ := by gcongr
    have := Real.log_le_log (by linarith) hdn
    rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by positivity) (by linarith)]
      at this
    linarith
  have hlog4 : Real.log 4 ≤ 3 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hsq : Real.log (4 * Real.sqrt d) = Real.log 4 + Real.log d / 2 := by
    rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr (by linarith)).ne',
      Real.log_sqrt (by linarith)]
  have hlogpos : 0 ≤ Real.log (4 * Real.sqrt d) := by
    apply Real.log_nonneg
    have : 1 ≤ Real.sqrt d := by rw [Real.one_le_sqrt]; exact hd1
    linarith
  have hlb : Real.log (4 * Real.sqrt d) ≤ (4 + Real.log CDeg) * ℓ := by
    rw [hsq]; nlinarith
  calc (d : ℝ) * Real.log (4 * Real.sqrt d) ≤ (CDeg * M ^ 2 * ℓ) * ((4 + Real.log CDeg) * ℓ) :=
        mul_le_mul hdle hlb hlogpos (by positivity)
    _ = CDeg * (4 + Real.log CDeg) * M ^ 2 * ℓ ^ 2 := by ring

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.hankel_count_constant__sol := @SymBoolFunc.hankel_count_constant__sol
