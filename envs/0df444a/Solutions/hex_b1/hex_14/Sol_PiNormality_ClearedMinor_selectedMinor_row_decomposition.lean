-- Prove2me | solution 1 for PiNormality.ClearedMinor.selectedMinor_row_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:29:09.616339+00:00
-- url     : https://prove2.me/submissions/fa9ae907-7918-48a4-8bcb-0b9a41e0923a

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Theorems.hex_9c.hex_14.Thm_PiNormality_ClearedRows_selectedMinor_expansion
import Theorems.hex_d5.hex_6c.Thm_PiNormality_TaylorDenominator_product_coeff_integral
namespace OAI

namespace PiExponent

open scoped BigOperators

namespace InterpolationMatrix







theorem gaussian_center_cast (j : ℕ) (p : ℤ) :
    (((⟨0, 2 * (j : ℤ) * p⟩ : GaussianInt) : ℂ)) =
      (j : ℂ) * (2 * Complex.I * (p : ℂ)) := by
  simp only [GaussianInt.toComplex_def', Int.cast_zero, Int.cast_mul,
    Int.cast_ofNat, Int.cast_natCast, zero_add]
  ring



end InterpolationMatrix

namespace MatrixArithmetic





































theorem ceil_log_weight_pos {q : ℕ} (hq : 2 ≤ q) :
    0 < (⌈Real.log (q : ℝ)⌉₊ : ℝ) := by
  have hqR : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  exact lt_of_lt_of_le (Real.log_pos hqR) (Nat.le_ceil _)





























end MatrixArithmetic

end PiExponent

end OAI

open scoped BigOperators
open OAI.PiExponent

namespace PiNormality.ClearedRows

open InterpolationMatrix











/-- Ordinary integer coefficients remain after extracting the common-base powers. -/
theorem row_scalar_integral {m : ℕ} (T e β : Fin m → ℕ) (a : Fin m →₀ ℕ)
    (hdeg : ∀ i, a i - β i ≤ e i) (k : ℕ) :
    (∏ i, (Nat.lcmUpto (T i - 1) : ℂ) ^ e i) *
      (∏ i, ((a i).choose (β i) : ℂ)) *
      (∏ i, truncatedLog (T i) ^ (a i - β i)).coeff k ∈ (Int.castRingHom ℂ).range := by
  have h := TaylorDenominator.product_coeff_integral T e (fun i => a i - β i) hdeg k
  have hc : (∏ i, ((a i).choose (β i) : ℂ)) ∈ (Int.castRingHom ℂ).range := by
    exact ⟨(∏ i, ((a i).choose (β i) : ℤ)), by simp⟩
  convert (Int.castRingHom ℂ).range.mul_mem h hc using 1
  unfold truncatedLog
  ring











theorem clearedScalar_integer {m : ℕ} (T e β : Fin m → ℕ) (s : ℕ)
    (a : Fin m →₀ ℕ) (l : ℕ) (hdeg : ∀ i, a i - β i ≤ e i) :
    clearedScalar T e β s a l ∈ (Int.castRingHom ℂ).range := by
  unfold clearedScalar
  split
  · exact row_scalar_integral _ _ _ _ hdeg _
  · exact (Int.castRingHom ℂ).range.zero_mem



theorem vectorCoordinate_integral {m : ℕ} (p : Fin m → ℤ)
    (j : ℕ) (a : Fin m →₀ ℕ) (l h : ℕ) (α : Fin m → ℕ) :
    vectorCoordinate p j a l h α ∈ GaussianInt.toComplex.range := by
  classical
  unfold vectorCoordinate centerFactor
  apply GaussianInt.toComplex.range.mul_mem
  · exact ⟨(h.choose l : GaussianInt), by simp⟩
  apply GaussianInt.toComplex.range.prod_mem
  intro i _
  apply GaussianInt.toComplex.range.mul_mem
  · exact ⟨((α i).choose (a i) : GaussianInt), by simp⟩
  apply GaussianInt.toComplex.range.pow_mem
  exact ⟨(⟨0, 2 * (j : ℤ) * p i⟩ : GaussianInt), gaussian_center_cast j (p i)⟩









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



theorem label_degree {m : ℕ} {H : ℝ} {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {a : Fin m →₀ ℕ} (ha : a ∈ labels w H) (i : Fin m) :
    a i ≤ ⌊H / w i⌋₊ := by
  apply Nat.le_floor
  apply (le_div_iff₀ (hw i)).mpr
  rw [mul_comm]
  exact (Finset.single_le_sum (f := fun j => w j * (a j : ℝ))
    (fun j _ => mul_nonneg (hw j).le (Nat.cast_nonneg _)) (Finset.mem_univ i)).trans
      ((mem_labels w hw H a).mp ha)



open MatrixArithmetic



end PiNormality.ClearedRows

open scoped BigOperators
open OAI.PiExponent
open PiNormality.ClearedRows
open InterpolationMatrix MatrixArithmetic

namespace PiNormality.ClearedMinor

noncomputable section



theorem sum_labels {m K : ℕ} (w : Fin m → ℝ) (w0 H : ℝ) (j : Fin K)
    (f : (Fin m →₀ ℕ) → ℕ → ℂ) :
    (∑ t : Label K w w0 H, if t.1 = j then f t.2.1.1 t.2.2.val else 0) =
      ∑ a ∈ labels w H, ∑ l ∈ Finset.range (⌊H / w0⌋₊ + 1), f a l := by
  classical
  rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
  · simp only [ite_true, Fintype.sum_prod_type]
    simp_rw [Fin.sum_univ_eq_sum_range]
    exact Finset.sum_attach (labels w H) (fun a => ∑ l ∈ Finset.range (⌊H / w0⌋₊ + 1), f a l)
  · intro i _ hij
    simp [hij]
  · simp

































end
end PiNormality.ClearedMinor
open scoped BigOperators Topology
open Filter Topology Asymptotics OAI OAI.PiExponent
open OAI.PiExponent.InterpolationMatrix OAI.PiExponent.MatrixArithmetic
open PiNormality PiNormality.ClearedRows
open PiNormality.ClearedMinor
theorem solution {m K : ℕ} {w0 v0 θ F H : ℝ}
    (p : Fin m → ℤ) (b : ℕ) (hb : b ≠ 0) (n q : Fin m → ℕ)
    (hqn : ∀ i, q i = b ^ n i) (hq : ∀ i, 2 ≤ q i) (hw0 : 0 < w0)
    (selection : Row K v0 θ (logWeights q) H → Column w0 (logWeights q) H) :
    (∀ (ρ : Row K v0 θ (logWeights q) H) (t : Label K (logWeights q) w0 H),
      labelScalar (F := F) q ρ t ∈ (Int.castRingHom ℂ).range) ∧
    (∀ t σ, labelVector p selection t σ ∈ GaussianInt.toComplex.range) ∧
    (∀ ρ σ, clearedMatrix (F := F) p q selection ρ σ =
      ∑ t, ((b : ℂ) ^ (labelCost n t - rowOffset n ρ) * labelScalar (F := F) q ρ t) *
        labelVector p selection t σ) := by
  refine ⟨?_, fun t σ => vectorCoordinate_integral _ _ _ _ _ _, ?_⟩
  · intro ρ t
    unfold labelScalar
    split
    · apply clearedScalar_integer
      intro i
      exact (Nat.sub_le _ _).trans (label_degree (fun i => ceil_log_weight_pos (hq i)) t.2.1.2 i)
    · exact (Int.castRingHom ℂ).range.zero_mem
  · intro ρ σ
    rw [clearedMatrix, selectedMinor_expansion p b hb n q hqn hq hw0 selection]
    rw [← sum_labels (logWeights q) w0 H ρ.1]
    apply Finset.sum_congr rfl
    intro t _
    dsimp only [labelScalar, labelVector, rowOffset, labelCost]
    split
    · rename_i ht
      rw [ht]
    · simp
