-- Prove2me | solution 1 for PiNormality.RestrictedComparison.powerDenominatorLowerBound_of_aggregates
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:34:14.259485+00:00
-- url     : https://prove2.me/submissions/a853c5e0-1976-46b9-988c-72466b0e1c1f

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation
import Definitions.hex_4e.hex_d2.Def_PiBaseB_Approximation_Parameters
import Definitions.hex_f3.hex_fc.Def_PiBaseB_ResearchRestrictedComparison
import Definitions.hex_88.hex_3f.Def_PiBaseB_ResearchRestrictedParameters
import Theorems.hex_74.hex_cd.Thm_OAI_PiExponent_MatrixArithmetic_meanRowWeight_le_theta
import Theorems.hex_00.hex_b8.Thm_PiNormality_RestrictedComparison_tendsto_collisionRate
import Theorems.hex_2e.hex_56.Thm_PiNormality_RestrictedParameters_exists_data
namespace OAI

open scoped BigOperators

namespace PiExponent.InterpolationMatrix

theorem exists_full_row_minor_of_surjective
    {R C K : Type*} [Fintype R] [Fintype C] [DecidableEq R] [Field K]
    (A : Matrix R C K) (hA : Function.Surjective A.mulVecLin) :
    ∃ selection : R → C, Function.Injective selection ∧
      (A.submatrix id selection).det ≠ 0 := by
  classical
  obtain ⟨B, hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hA
  have hexp : (A * B).det =
      ∑ p : R → C, (A.submatrix id p).det * ∏ i, B (p i) i := by
    calc
      (A * B).det = ∑ p : R → C, ∑ σ : Equiv.Perm R,
          ((Equiv.Perm.sign σ : ℤ) : K) * ∏ i, A (σ i) (p i) * B (p i) i := by
        simp only [Matrix.det_apply', Matrix.mul_apply, Finset.prod_univ_sum,
          Finset.mul_sum, Fintype.piFinset_univ]
        rw [Finset.sum_comm]
      _ = ∑ p : R → C, (A.submatrix id p).det * ∏ i, B (p i) i := by
        apply Finset.sum_congr rfl
        intro p hp
        simp only [Matrix.det_apply', Matrix.submatrix_apply, id_eq,
          Finset.prod_mul_distrib, ← mul_assoc, ← Finset.sum_mul]
  have hsum : (∑ p : R → C, (A.submatrix id p).det * ∏ i, B (p i) i) ≠ 0 := by
    rw [← hexp, hB, Matrix.det_one]
    exact one_ne_zero
  obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hdet : (A.submatrix id p).det ≠ 0 := by
    intro h
    apply hp
    rw [h, zero_mul]
  refine ⟨p, ?_, hdet⟩
  intro i j hij
  by_contra hne
  exact hdet (Matrix.det_zero_of_column_eq hne (fun k => congrArg (A k) hij))

end PiExponent.InterpolationMatrix

end OAI


namespace OAI

namespace PiExponent.Arithmetic

theorem lcmConstant_pos : 0 < lcmConstant := by
  have h : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  dsimp [lcmConstant]
  linarith

end PiExponent.Arithmetic

end OAI


/-! Extracted parameter lemmas for approximations with power denominators.
The selection and geometric fields follow the upstream PiExponent construction. -/

open Filter
open scoped Topology
open OAI OAI.PiExponent

namespace PiNormality.RestrictedParameters

/-- The exponent is unbounded among the assumed examples, so the denominators
are unbounded as natural numbers. -/
theorem cofinal_power_denominators {b : ℕ} (hb : 2 ≤ b) {nu : ℝ}
    (h : ∀ N : ℕ, ∃ e : ℕ, ∃ p : ℤ, N ≤ e ∧
        |Real.pi - (p : ℝ) / (b ^ e : ℕ)| ≤ ((b ^ e : ℕ) : ℝ) ^ (-nu)) :
    ∀ Q : ℕ, ∃ p : ℤ, ∃ q : ℕ, Q ≤ q ∧
      |Real.pi - (p : ℝ) / q| ≤ (q : ℝ) ^ (-nu) ∧ ∃ e : ℕ, q = b ^ e := by
  intro Q
  obtain ⟨e, p, he, ha⟩ := h Q
  exact ⟨p, b ^ e, he.trans (Nat.le_of_lt (Nat.lt_pow_self (by omega : 1 < b))), ha, e, rfl⟩

namespace Data

variable {b : ℕ} {nu Lambda c : ℝ} (d : Data b nu Lambda c)

theorem total_error_lt_gap :
    nu / d.F0 +
      ((Lambda * d.F0 * (d.m : ℝ) + 2 * Real.log 2) / (d.v0 : ℝ) +
        100 * (d.K : ℝ) / (d.w0 : ℝ)) +
      (Lambda * (∑ i : Fin d.m, 1 / d.x (i.val + 1)) +
        weightErrorCoefficient nu 1 d.K / d.wstar) <
      nu * ((d.base.A : ℝ) * (1 - d.base.eta) - d.base.theta) -
        (1 - (d.base.A : ℝ) * (1 - d.base.eta)) := by
  have h1 := d.initial_margin
  have h2 := d.dimension_margin
  have h3 := d.weight_margin
  have h4 := d.epsilon_lt_gap
  linarith

theorem collision_exceeds_one_add_error :
    1 + (nu / d.F0 +
      ((Lambda * d.F0 * (d.m : ℝ) + 2 * Real.log 2) / (d.v0 : ℝ) +
        100 * (d.K : ℝ) / (d.w0 : ℝ)) +
      (Lambda * (∑ i : Fin d.m, 1 / d.x (i.val + 1)) +
        weightErrorCoefficient nu 1 d.K / d.wstar)) <
      c * (d.base.eta ^ 2 * (d.K : ℝ) * (d.base.theta : ℝ) ^ d.m /
        (((d.m : ℝ) + 1) * (d.v0 : ℝ) * (d.base.A : ℝ) ^ d.m)) := by
  have h1 := d.initial_margin
  have h2 := d.dimension_margin
  have h3 := d.weight_margin
  have h4 := d.epsilon_le_half
  have h5 := d.collision_margin
  linarith

theorem error_sum_eq : d.arithmeticError + d.analyticError =
    nu / d.F0 +
      ((Lambda * d.F0 * (d.m : ℝ) + 2 * Real.log 2) / (d.v0 : ℝ) +
        100 * (d.K : ℝ) / (d.w0 : ℝ)) +
      (Lambda * (∑ i : Fin d.m, 1 / d.x (i.val + 1)) +
        weightErrorCoefficient nu 1 d.K / d.wstar) := by
  unfold arithmeticError analyticError translationError holomorphicError weightErrorCoefficient
  ring

theorem error_sum_lt_gap : d.arithmeticError + d.analyticError <
    nu * ((d.base.A : ℝ) * (1 - d.base.eta) - d.base.theta) -
      (1 - (d.base.A : ℝ) * (1 - d.base.eta)) := by
  rw [d.error_sum_eq]
  exact d.total_error_lt_gap

theorem collision_exceeds_error_sum : 1 + d.arithmeticError + d.analyticError <
    c * (d.base.eta ^ 2 * (d.K : ℝ) * (d.base.theta : ℝ) ^ d.m /
      (((d.m : ℝ) + 1) * (d.v0 : ℝ) * (d.base.A : ℝ) ^ d.m)) := by
  rw [add_assoc, d.error_sum_eq]
  exact d.collision_exceeds_one_add_error

end Data

end PiNormality.RestrictedParameters


namespace OAI

namespace PiExponent

open scoped BigOperators

namespace InterpolationMatrix

end InterpolationMatrix

namespace MatrixArithmetic

theorem meanRowWeight_nonneg {m : ℕ} (K : ℕ) (v0 θ : ℝ) (q : Fin m → ℕ)
    {H : ℝ} (hH : 0 ≤ H) : 0 ≤ meanRowWeight K v0 θ q H := by
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro ρ hρ
    exact Finset.sum_nonneg (fun i hi => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · exact mul_nonneg (Nat.cast_nonneg _) hH

end MatrixArithmetic

end PiExponent

end OAI


/-! Terminal implications for power-denominator approximations, with the analytic,
interpolation, and improved arithmetic inputs stated separately. -/

open Filter
open scoped Topology
open OAI OAI.PiExponent PiNormality.RestrictedParameters

namespace PiNormality.RestrictedComparison

theorem collisionConstant_pos : 0 < collisionConstant := by
  unfold collisionConstant
  exact div_pos (Real.log_pos (by norm_num)) (by norm_num)

theorem actualMean_bounds {b : ℕ} {nu : ℝ} (d : FixedData b nu) (H : ℝ) (hH : 0 < H) :
    0 ≤ actualMean d H ∧ actualMean d H ≤ (d.base.theta : ℝ) := by
  exact ⟨MatrixArithmetic.meanRowWeight_nonneg _ _ _ _ hH.le,
    MatrixArithmetic.meanRowWeight_le_theta (finiteDenominators d)
      (finiteDenominators_two_le d) (Nat.zero_lt_of_lt d.K_pos)
      d.v0_pos d.base.theta_pos hH⟩

theorem determinant_bounds_inconsistent (nu theta x mean ear ean erra errn col value : ℝ)
    (hnu : 0 ≤ nu) (hx : 0 ≤ x) (hmean : mean ≤ theta)
    (hgap : ear + ean + erra + errn < nu * (x-theta) - (1-x))
    (hcol : 1 + ear + ean + erra + errn < col)
    (hlo : -(1-x)-ear-erra ≤ value)
    (hhi : value ≤ ean+errn+max (-col) (-nu*(x-mean))) : False := by
  rcases le_total (-col) (-nu*(x-mean)) with h | h
  · rw [max_eq_right h] at hhi
    nlinarith only [hhi,hlo,hgap,mul_nonneg hnu (sub_nonneg.mpr hmean)]
  · rw [max_eq_left h] at hhi
    linarith only [hhi,hlo,hcol,hx]

theorem no_fixed_data {b : ℕ}
    (geometry : GlobalInterpolationStatement b) (analytic : AnalyticAggregateStatement b)
    (arithmetic : ArithmeticAggregateStatement b)
    (nu : ℝ) (hnu : 1 < nu) (d : FixedData b nu) : False := by
  classical
  obtain ⟨erra, hear, hlower⟩ := arithmetic nu hnu d
  obtain ⟨errn, hen, hupper⟩ := analytic nu hnu d
  let x : ℝ := (d.base.A : ℝ) * (1 - d.base.eta)
  have hx : 0 < x := mul_pos d.base.A_pos (sub_pos.mpr d.base.eta_lt_one)
  have hsum : Tendsto (fun H : ℝ => d.arithmeticError + d.analyticError + erra H + errn H)
      atTop (𝓝 (d.arithmeticError + d.analyticError + 0 + 0)) :=
    (tendsto_const_nhds.add hear).add hen
  have hsmall : ∀ᶠ H : ℝ in atTop,
      d.arithmeticError + d.analyticError + erra H + errn H <
        nu * (x - d.base.theta) - (1 - x) :=
    hsum.eventually (Iio_mem_nhds (by simpa [x] using d.error_sum_lt_gap))
  have hdiff : Tendsto (fun H : ℝ =>
      collisionRate d H - (1 + d.arithmeticError + d.analyticError + erra H + errn H))
      atTop (𝓝 (collisionLimit d - (1 + d.arithmeticError + d.analyticError + 0 + 0))) :=
    (tendsto_collisionRate d).sub ((tendsto_const_nhds.add hear).add hen)
  have hlarge : ∀ᶠ H : ℝ in atTop,
      0 < collisionRate d H - (1 + d.arithmeticError + d.analyticError + erra H + errn H) := by
    apply hdiff.eventually (Ioi_mem_nhds ?_)
    have hlim := d.collision_exceeds_error_sum
    change 1 + d.arithmeticError + d.analyticError < collisionLimit d at hlim
    linarith
  have hcontra : ∀ᶠ H : ℝ in atTop, ¬ Function.Surjective (actualMatrix d H).mulVecLin := by
    filter_upwards [hsmall,hlarge,hupper,hlower,eventually_gt_atTop (0 : ℝ)]
      with H hsm hlg hhi hlo hH
    intro hsurj
    obtain ⟨sel, _, hdet⟩ := InterpolationMatrix.exists_full_row_minor_of_surjective
      (actualMatrix d H) hsurj
    have hd : (actualMinor d H sel).det ≠ 0 := hdet
    exact determinant_bounds_inconsistent nu d.base.theta x (actualMean d H)
      d.arithmeticError d.analyticError (erra H) (errn H) (collisionRate d H) _
      (by linarith) hx.le (actualMean_bounds d H hH).2 hsm (by linarith) (hlo sel hd) (hhi sel hd)
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.mp hcontra
  obtain ⟨H, hH, hsurj⟩ := geometry nu hnu d L
  exact hL H hH hsurj

theorem _root_.PiBaseBProof.PiNormality_RestrictedComparison_powerDenominatorLowerBound_of_aggregates {b : ℕ} (hb : 2 ≤ b)
    (geometry : GlobalInterpolationStatement b) (analytic : AnalyticAggregateStatement b)
    (arithmetic : ArithmeticAggregateStatement b) : PowerDenominatorLowerBound b := by
  intro nu hnu
  by_contra h
  rw [Filter.eventually_atTop] at h
  push Not at h
  have hc : ∀ N : ℕ, ∃ e : ℕ, ∃ p : ℤ, N ≤ e ∧
      |Real.pi - (p : ℝ) / (b ^ e : ℕ)| ≤ ((b ^ e : ℕ) : ℝ) ^ (-nu) := by
    intro N
    obtain ⟨e, he, p, hp⟩ := h N
    exact ⟨e,p,he,hp⟩
  obtain ⟨d⟩ := exists_data b nu Arithmetic.lcmConstant collisionConstant hnu
    Arithmetic.lcmConstant_pos collisionConstant_pos (cofinal_power_denominators hb hc)
  exact no_fixed_data geometry analytic arithmetic nu hnu d

end PiNormality.RestrictedComparison

theorem solution : type_of% @PiBaseBProof.PiNormality_RestrictedComparison_powerDenominatorLowerBound_of_aggregates := @PiBaseBProof.PiNormality_RestrictedComparison_powerDenominatorLowerBound_of_aggregates
