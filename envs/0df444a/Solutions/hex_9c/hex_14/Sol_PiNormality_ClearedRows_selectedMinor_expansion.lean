-- Prove2me | solution 1 for PiNormality.ClearedRows.selectedMinor_expansion
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:00:43.153667+00:00
-- url     : https://prove2.me/submissions/37d49d9a-166d-46dc-a6ae-b82b6140146a

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Theorems.hex_3e.hex_95.Thm_PiNormality_ClearedRows_cleared_entry_expansion
namespace OAI

namespace PiExponent

open scoped BigOperators

namespace InterpolationMatrix











end InterpolationMatrix

namespace MatrixArithmetic





































theorem ceil_log_weight_pos {q : ℕ} (hq : 2 ≤ q) :
    0 < (⌈Real.log (q : ℝ)⌉₊ : ℝ) := by
  have hqR : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  exact lt_of_lt_of_le (Real.log_pos hqR) (Nat.le_ceil _)





























end MatrixArithmetic

end PiExponent

end OAI

namespace OAI

open scoped BigOperators

namespace PiExponent.InterpolationMatrix

























theorem column_mem_iff {m : ℕ} {w0 H : ℝ} {w : Fin m → ℝ}
    (hw0 : 0 < w0) (hw : ∀ i, 0 < w i) (a : Fin (m + 1) → ℕ) :
    a ∈ PiExponent.realWeightedSimplex (columnWeights w0 w) H ↔
      w0 * (a 0 : ℝ) + ∑ i, w i * (a i.succ : ℝ) ≤ H := by
  have hp : ∀ i, 0 < columnWeights w0 w i := by
    intro i
    refine Fin.cases hw0 (fun j => hw j) i
  rw [PiExponent.mem_realWeightedSimplex hp, Fin.sum_univ_succ]
  rfl



theorem column_weight_le {m : ℕ} {w0 H : ℝ} {w : Fin m → ℝ}
    (hw0 : 0 < w0) (hw : ∀ i, 0 < w i) (c : Column w0 w H) :
    w0 * (c.1 0 : ℝ) + ∑ i, w i * (c.1 i.succ : ℝ) ≤ H :=
  (column_mem_iff hw0 hw c.1).mp c.2





















end PiExponent.InterpolationMatrix

end OAI

open scoped BigOperators
open OAI.PiExponent

namespace PiNormality.ClearedRows

open InterpolationMatrix





































theorem mem_labels {m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 < w i)
    (H : ℝ) (a : Fin m →₀ ℕ) :
    a ∈ labels w H ↔ ∑ i, w i * (a i : ℝ) ≤ H := by
  classical
  rw [labels, Finset.mem_map]
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact (mem_realWeightedSimplex hw).mp hv
  · intro h
    exact ⟨Finsupp.equivFunOnFinite a, (mem_realWeightedSimplex hw).mpr h,
      Finsupp.equivFunOnFinite.symm_apply_apply a⟩

theorem labels_column {m : ℕ} {w0 H : ℝ} {w : Fin m → ℝ}
    (hw0 : 0 < w0) (hw : ∀ i, 0 < w i) (c : Column w0 w H)
    (a : Fin m →₀ ℕ) (ha : ∀ i, a i ≤ c.1 i.succ) : a ∈ labels w H := by
  apply (mem_labels w hw H a).mpr
  have hs : (∑ i, w i * (a i : ℝ)) ≤ ∑ i, w i * (c.1 i.succ : ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast ha i) (hw i).le
  have hh := column_weight_le hw0 hw c
  have h0 : 0 ≤ w0 * (c.1 0 : ℝ) := mul_nonneg hw0.le (Nat.cast_nonneg _)
  linarith



theorem column_horizontal_degree {m : ℕ} {w0 H : ℝ} {w : Fin m → ℝ}
    (hw0 : 0 < w0) (hw : ∀ i, 0 < w i) (c : Column w0 w H) :
    c.1 0 ≤ ⌊H / w0⌋₊ := by
  apply Nat.le_floor
  apply (le_div_iff₀ hw0).mpr
  have hs : (0 : ℝ) ≤ ∑ i, w i * (c.1 i.succ : ℝ) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).le (Nat.cast_nonneg _))
  have hh := column_weight_le hw0 hw c
  linarith

open MatrixArithmetic



end PiNormality.ClearedRows
open scoped BigOperators Topology
open Filter Topology Asymptotics OAI OAI.PiExponent
open OAI.PiExponent.InterpolationMatrix OAI.PiExponent.MatrixArithmetic
open PiNormality PiNormality.ClearedRows
open PiNormality.ClearedRows
open PiNormality.ClearedRows
theorem solution {m K : ℕ} {w0 v0 θ F H : ℝ}
    (p : Fin m → ℤ) (b : ℕ) (hb : b ≠ 0) (n q : Fin m → ℕ)
    (hqn : ∀ i, q i = b ^ n i) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H)
    (ρ σ : Row K v0 θ (logWeights q) H) :
    (denominator q (fun i => truncationOrders q F v0 i - 1) H : ℂ) *
      (rowScale q (fun i => ρ.2.1 i.succ) : ℂ) *
        ((columnScale q (fun i => (selection σ).1 i.succ) : ℂ) *
          selectedMinor K w0 v0 θ F H p q selection ρ σ) =
    ∑ a ∈ labels (logWeights q) H, ∑ l ∈ Finset.range (⌊H / w0⌋₊ + 1),
      ((b : ℂ) ^ (cost n a - cost n (fun i => ρ.2.1 i.succ)) *
        clearedScalar (truncationOrders q F v0) (fun i => ⌊H / logWeights q i⌋₊)
          (fun i => ρ.2.1 i.succ) (ρ.2.1 0) a l) *
        vectorCoordinate p ρ.1.val a l ((selection σ).1 0) (fun i => (selection σ).1 i.succ) := by
  have hw : ∀ i, 0 < logWeights q i := fun i => ceil_log_weight_pos (hq i)
  have hqC (i : Fin m) : (q i : ℂ) = (b : ℂ) ^ n i := by
    rw [hqn i, Nat.cast_pow]
  have he := cleared_entry_expansion b hb n p (truncationOrders q F v0)
    (fun i => ⌊H / logWeights q i⌋₊) (fun i => ρ.2.1 i.succ)
    (fun i => (selection σ).1 i.succ) ρ.1.val (ρ.2.1 0) ((selection σ).1 0)
    ⌊H / w0⌋₊ (column_horizontal_degree hw0 hw (selection σ))
    (labels (logWeights q) H) (labels_column hw0 hw (selection σ))
  rw [← he]
  have hcenters : rationalCenters p q = (fun i => 2 * Complex.I * (p i : ℂ) / (b : ℂ) ^ n i) := by
    funext i
    change 2 * Complex.I * (p i : ℂ) / (q i : ℂ) = _
    rw [hqC i]
  simp only [denominator, rowScale, columnScale, selectedMinor, truncatedLogMatrix,
    matrix, Matrix.submatrix_apply, id_eq, Complex.ofReal_prod, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_inv, hcenters, hqC]
  ring
