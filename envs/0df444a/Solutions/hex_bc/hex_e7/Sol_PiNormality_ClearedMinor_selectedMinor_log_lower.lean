-- Prove2me | solution 1 for PiNormality.ClearedMinor.selectedMinor_log_lower
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:32:54.683855+00:00
-- url     : https://prove2.me/submissions/2423b7ec-be77-4d96-a931-7a85d7132648

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Theorems.hex_6c.hex_f7.Thm_PiNormality_ClearedMinor_cleared_det_exists
namespace OAI

namespace PiExponent

open scoped BigOperators

namespace InterpolationMatrix











end InterpolationMatrix

namespace MatrixArithmetic













theorem columnScale_pos {m : ℕ} {q : Fin m → ℕ} (hq : ∀ i, 0 < q i)
    (a : Fin m → ℕ) : 0 < columnScale q a := by
  exact Finset.prod_pos (fun i _ => pow_pos (by exact_mod_cast hq i) _)

theorem rowScale_pos {m : ℕ} {q : Fin m → ℕ} (hq : ∀ i, 0 < q i)
    (b : Fin m → ℕ) : 0 < rowScale q b :=
  inv_pos.mpr (columnScale_pos hq b)

theorem denominator_pos {m : ℕ} (q : Fin m → ℕ) (T : Fin m → ℕ) (H : ℝ) :
    0 < denominator q T H := by
  apply Finset.prod_pos
  intro i hi
  apply pow_pos
  exact_mod_cast Nat.pos_of_ne_zero (Nat.lcmUpto_ne_zero (T i))

theorem log_columnScale {m : ℕ} {q : Fin m → ℕ} (hq : ∀ i, 0 < q i)
    (a : Fin m → ℕ) :
    Real.log (columnScale q a) = ∑ i, (a i : ℝ) * Real.log (q i) := by
  rw [columnScale, Real.log_prod (by
    intro i hi
    exact pow_ne_zero _ (by exact_mod_cast (hq i).ne'))]
  simp only [Real.log_pow]

theorem log_rowScale {m : ℕ} {q : Fin m → ℕ} (hq : ∀ i, 0 < q i)
    (b : Fin m → ℕ) :
    Real.log (rowScale q b) = -(∑ i, (b i : ℝ) * Real.log (q i)) := by
  rw [rowScale, Real.log_inv, log_columnScale hq]













































end MatrixArithmetic

end PiExponent

end OAI

namespace OAI

namespace PiExponent.Arithmetic







theorem gaussian_norm_one_le (z : GaussianInt) (hz : z ≠ 0) :
    1 ≤ ‖(z : ℂ)‖ := by
  have hi : (1 : ℤ) ≤ z.norm := (GaussianInt.norm_pos.mpr hz)
  have hr : (1 : ℝ) ≤ (z.norm : ℝ) := by exact_mod_cast hi
  rw [GaussianInt.intCast_real_norm, Complex.normSq_eq_norm_sq] at hr
  have hn : 0 ≤ ‖(z : ℂ)‖ := norm_nonneg _
  nlinarith



theorem det_row_column_scale {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r c : ι → ℂ) :
    Matrix.det (fun i j => r i * (c j * A i j)) =
      (∏ i, r i) * (∏ j, c j) * A.det := by
  calc
    _ = (∏ i, r i) * (Matrix.of fun i j => c j * A i j).det :=
      Matrix.det_mul_column r (Matrix.of fun i j => c j * A i j)
    _ = _ := by rw [Matrix.det_mul_row c A]; ring













































end PiExponent.Arithmetic

end OAI

open scoped BigOperators
open OAI.PiExponent
open PiNormality.ClearedRows
open InterpolationMatrix MatrixArithmetic

namespace PiNormality.ClearedMinor

noncomputable section




















/-- Logarithmic size of the determinant after scaling rows and columns. -/
theorem scale_log {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (r c : I → ℝ) (hr : ∀ i, 0 < r i) (hc : ∀ i, 0 < c i)
    (hA : A.det ≠ 0) :
    Real.log ‖Matrix.det (fun i j => (r i : ℂ) * ((c j : ℂ) * A i j))‖ =
      (∑ i, Real.log (r i)) + (∑ i, Real.log (c i)) + Real.log ‖A.det‖ := by
  classical
  rw [Arithmetic.det_row_column_scale, norm_mul, norm_mul, norm_prod, norm_prod]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr _), abs_of_pos (hc _)]
  have hrp : 0 < ∏ i, r i := Finset.prod_pos (fun i _ => hr i)
  have hcp : 0 < ∏ i, c i := Finset.prod_pos (fun i _ => hc i)
  rw [Real.log_mul (mul_pos hrp hcp).ne' (norm_ne_zero_iff.mpr hA),
    Real.log_mul hrp.ne' hcp.ne', Real.log_prod (fun i _ => (hr i).ne'),
    Real.log_prod (fun i _ => (hc i).ne')]

theorem rowOffset_log {m K : ℕ} {v0 θ H : ℝ} (b : ℕ) (n q : Fin m → ℕ)
    (hqn : ∀ i, q i = b ^ n i) :
    (∑ ρ : Row K v0 θ (logWeights q) H, (rowOffset n ρ : ℝ)) * Real.log b =
      rowCost K v0 θ q H := by
  unfold rowCost rowOffset cost
  simp only [Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ρ _
  apply Finset.sum_congr rfl
  intro i _
  rw [hqn, Nat.cast_pow, Real.log_pow]
  ring














end
end PiNormality.ClearedMinor
open scoped BigOperators Topology
open Filter Topology Asymptotics OAI OAI.PiExponent
open OAI.PiExponent.InterpolationMatrix OAI.PiExponent.MatrixArithmetic
open PiNormality PiNormality.ClearedRows
open PiNormality.ClearedMinor
open PiNormality.ClearedMinor
theorem solution {m K : ℕ} {w0 v0 θ F H : ℝ}
    (p : Fin m → ℤ) (b : ℕ) (hb : 2 ≤ b) (n q : Fin m → ℕ)
    (hqn : ∀ i, q i = b ^ n i) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H)
    (A : ℕ) (bad : Finset (Label K (logWeights q) w0 H))
    (hbad : ∀ t ∉ bad, A ≤ labelCost n t)
    (hdet : (selectedMinor K w0 v0 θ F H p q selection).det ≠ 0) :
    (((Fintype.card (Row K v0 θ (logWeights q) H) - bad.card) * A : ℕ) : ℝ) * Real.log b -
      (Fintype.card (Row K v0 θ (logWeights q) H) : ℝ) *
        Real.log (denominator q (fun i => truncationOrders q F v0 i - 1) H) - columnCost q selection ≤
      Real.log ‖(selectedMinor K w0 v0 θ F H p q selection).det‖ := by
  let J := Row K v0 θ (logWeights q) H
  let M := Fintype.card J
  let B := clearedMatrix (F := F) p q selection
  let D := denominator q (fun i => truncationOrders q F v0 i - 1) H
  let R (ρ : J) := rowScale q (fun i => ρ.2.1 i.succ)
  let C (σ : J) := columnScale q (fun i => (selection σ).1 i.succ)
  let V := selectedMinor K w0 v0 θ F H p q selection
  have hqp : ∀ i, 0 < q i := fun i => lt_of_lt_of_le (by decide) (hq i)
  have hD : 0 < D := denominator_pos _ _ _
  have hR (i : J) : 0 < R i := rowScale_pos hqp _
  have hC (i : J) : 0 < C i := columnScale_pos hqp _
  have hform : B = fun i j => ((D * R i : ℝ) : ℂ) * ((C j : ℂ) * V i j) := by
    ext i j
    dsimp only [B, clearedMatrix, D, R, C, V]
    rw [Complex.ofReal_mul]
  have hB : B.det ≠ 0 := by
    rw [hform, Arithmetic.det_row_column_scale]
    apply mul_ne_zero _ hdet
    apply mul_ne_zero
    · apply Finset.prod_ne_zero_iff.mpr
      intro i _
      exact_mod_cast (mul_pos hD (hR i)).ne'
    · apply Finset.prod_ne_zero_iff.mpr
      intro i _
      exact_mod_cast (hC i).ne'
  have hlogEq : Real.log ‖B.det‖ =
      (M : ℝ) * Real.log D - rowCost K v0 θ q H + columnCost q selection +
        Real.log ‖V.det‖ := by
    rw [hform, scale_log V _ _ (fun i => mul_pos hD (hR i)) hC hdet]
    simp_rw [Real.log_mul hD.ne' (hR _).ne']
    simp only [R, C, log_rowScale hqp, log_columnScale hqp, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_neg_distrib,
      rowCost, columnCost, M, J]
    ring
  let U := (M - bad.card) * A
  let W := ∑ ρ : J, rowOffset n ρ
  obtain ⟨z, hz⟩ := cleared_det_exists (F := F) p b (by omega) n q hqn hq hw0 selection A bad hbad
  change B.det = (b : ℂ) ^ (U - W) * (z : ℂ) at hz
  have hzn : z ≠ 0 := by
    intro hzero
    rw [hzero, map_zero, mul_zero] at hz
    exact hB hz
  have hbp : 0 < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hb1 : 1 ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  have hnormz : (0 : ℝ) < ‖(z : ℂ)‖ := lt_of_lt_of_le zero_lt_one
    (Arithmetic.gaussian_norm_one_le z hzn)
  have hpow : ((U - W : ℕ) : ℝ) * Real.log b ≤ Real.log ‖B.det‖ := by
    rw [hz, norm_mul, norm_pow, Complex.norm_natCast, Real.log_mul
      (pow_pos hbp _).ne' hnormz.ne', Real.log_pow]
    have hh := Real.log_nonneg (Arithmetic.gaussian_norm_one_le z hzn)
    linarith
  have hNat : (U : ℝ) - (W : ℝ) ≤ ((U - W : ℕ) : ℝ) := by
    apply sub_le_iff_le_add.mpr
    exact_mod_cast (by omega : U ≤ (U - W) + W)
  have hwc : (W : ℝ) * Real.log b = rowCost K v0 θ q H := by
    simpa only [W, Nat.cast_sum] using rowOffset_log (K := K) (v0 := v0) (θ := θ) (H := H) b n q hqn
  have hReal := mul_le_mul_of_nonneg_right hNat (Real.log_nonneg hb1)
  rw [hlogEq] at hpow
  change (U : ℝ) * _ - (M : ℝ) * _ - _ ≤ _
  linarith
