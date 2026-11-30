-- Prove2me | solution 1 for NeuralCollapseUFM.convex_program_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:06:48.999129+00:00
-- url     : https://prove2.me/submissions/eeadb032-7a30-4d6f-8765-be4e3268830f

import Mathlib
import Definitions.hex_43.hex_76.Def_NeuralCollapseUFM_Basic

open Matrix Filter Topology

namespace NeuralCollapseUFM

theorem _root_.solution {K d n : ℕ} (hK : 2 ≤ K) (hn : 1 ≤ n)
    (lamW lamH lamb : ℝ) (hW : 0 < lamW) (hH : 0 < lamH) (hb : 0 < lamb)
    (Z : Matrix (Fin K) (Fin K × Fin n) ℝ) (b : Fin K → ℝ)
    (hmin : ∀ (Z' : Matrix (Fin K) (Fin K × Fin n) ℝ) (b' : Fin K → ℝ),
      convexObjective lamW lamH lamb Z b ≤ convexObjective lamW lamH lamb Z' b') :
    ∀ x : Params K d n, convexObjective lamW lamH lamb Z b ≤ objective lamW lamH lamb x := by
  classical
  rintro ⟨W, H, b'⟩
  apply (hmin (W * H) b').trans
  suffices h : Real.sqrt (lamW * lamH) * nuclearNorm (W * H) ≤
      lamW / 2 * frobSq W + lamH / 2 * frobSq H by
    unfold convexObjective objective logits
    dsimp only
    linarith
  have hs : ((W * H) * (W * H)ᵀ).IsHermitian := by
    simpa using Matrix.isHermitian_mul_conjTranspose_self (W * H)
  unfold nuclearNorm
  rw [hs.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  change Real.sqrt (lamW * lamH) * (∑ i, Real.sqrt (hs.eigenvalues i)) ≤ _
  let U : Matrix (Fin K) (Fin K) ℝ := hs.eigenvectorUnitary
  let A := Uᵀ * W
  let B := A * H
  let σ := fun i => Real.sqrt (hs.eigenvalues i)
  let D := Matrix.diagonal (fun i => (σ i)⁻¹)
  let V := D * B
  have uort : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hs.eigenvectorUnitary
  have ev (i) : σ i ^ 2 = hs.eigenvalues i := by
    apply Real.sq_sqrt
    have hp : ((W * H) * (W * H)ᵀ).PosSemidef := by simpa using Matrix.posSemidef_self_mul_conjTranspose (W * H)
    exact hp.eigenvalues_nonneg i
  have gram : B * Bᵀ = Matrix.diagonal hs.eigenvalues := by
    have h := hs.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    simpa [B,A,U, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.star_eq_conjTranspose, Function.comp_def] using h
  have bv : B * Vᵀ = Matrix.diagonal σ := by
    have vt : Vᵀ = Bᵀ * D := by rw [show V = D * B from rfl, Matrix.transpose_mul, show Dᵀ = D from Matrix.diagonal_transpose _]
    rw [vt, ← Matrix.mul_assoc, gram, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    change hs.eigenvalues i * (σ i)⁻¹ = σ i
    rw [← ev i]
    by_cases hz : σ i = 0 <;> simp [hz, pow_two, mul_assoc]
  have vv : V * Vᵀ = Matrix.diagonal (fun i => if σ i = 0 then 0 else 1) := by
    change (D * B) * Vᵀ = _
    rw [Matrix.mul_assoc, bv, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hz : σ i = 0 <;> simp [hz]
  let C := Aᵀ * V
  have trF {m p : Type} [Fintype m] [Fintype p] (T : Matrix m p ℝ) :
      (T * Tᵀ).trace = frobSq T := by simp [Matrix.trace, Matrix.mul_apply, frobSq, pow_two]
  have fa : frobSq A = frobSq W := by
    rw [← trF, ← trF]
    simp only [A, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [← Matrix.mul_assoc, Matrix.mul_assoc Uᵀ W Wᵀ, Matrix.trace_mul_cycle, uort, Matrix.one_mul]
  have fc : frobSq C ≤ frobSq A := by
    rw [← trF]
    simp only [C, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [← Matrix.mul_assoc, Matrix.mul_assoc Aᵀ V Vᵀ, vv]
    simp only [Matrix.trace, frobSq]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    rw [Matrix.diag_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
    apply Finset.sum_le_sum
    intro j _
    split_ifs <;> nlinarith [sq_nonneg (A j i)]
  have pairing : (∑ i, ∑ j, C i j * H i j) = ∑ i, σ i := by
    calc
      _ = (H * Cᵀ).trace := by simp [Matrix.trace, Matrix.mul_apply, mul_comm]
      _ = (B * Vᵀ).trace := by
        simp only [C, B, Matrix.transpose_mul, Matrix.transpose_transpose]
        rw [Matrix.trace_mul_cycle', ← Matrix.mul_assoc]
      _ = _ := by simp [bv, Matrix.trace_diagonal]
  have young (i j) : Real.sqrt (lamW * lamH) * (C i j * H i j) ≤
      lamW / 2 * C i j ^ 2 + lamH / 2 * H i j ^ 2 := by
    rw [Real.sqrt_mul hW.le]
    nlinarith only [sq_nonneg (Real.sqrt lamW * C i j - Real.sqrt lamH * H i j),
      congrArg (fun t : ℝ => t * C i j ^ 2) (Real.sq_sqrt hW.le),
      congrArg (fun t : ℝ => t * H i j ^ 2) (Real.sq_sqrt hH.le)]
  change Real.sqrt (lamW * lamH) * (∑ i, σ i) ≤ _
  rw [← pairing]
  calc
    _ ≤ ∑ i, ∑ j, (lamW / 2 * C i j ^ 2 + lamH / 2 * H i j ^ 2) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => young i j
    _ = lamW / 2 * frobSq C + lamH / 2 * frobSq H := by
      simp only [frobSq, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by rw [fa] at fc; gcongr

end NeuralCollapseUFM
