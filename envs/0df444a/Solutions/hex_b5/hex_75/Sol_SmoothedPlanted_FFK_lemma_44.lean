-- Prove2me | solution 1 for SmoothedPlanted.FFK.lemma_44
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-30T03:05:13.93141+00:00
-- url     : https://prove2.me/submissions/e08c8278-9e8d-4b7e-ba00-732e4523b87a

import Definitions.hex_a3.hex_3d.Def_SmoothedPlanted_FFK_Dual
import Definitions.hex_0c.hex_03.Def_SmoothedPlanted_FFK_Certifiable

open scoped BigOperators
open MeasureTheory ProbabilityTheory

noncomputable section

open SmoothedPlanted.FFK Matrix
open scoped Matrix.Norms.L2Operator

lemma psd_entry_sum {ι : Type} [Fintype ι] {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ ∑ x, ∑ y, A x y * B x y := by
  have h := (hA.hadamard hB).dotProduct_mulVec_nonneg (fun _ => 1)
  simpa [dotProduct, Matrix.mulVec, Matrix.hadamard] using h

lemma quad_le_norm {q : ℕ} (P : Matrix (Fin q) (Fin q) ℝ) (x : Fin q → ℝ) :
    x ⬝ᵥ (P *ᵥ x) ≤ ‖P‖ * (x ⬝ᵥ x) := by
  set X : EuclideanSpace ℝ (Fin q) := (EuclideanSpace.equiv (Fin q) ℝ).symm x
  have h2 := Matrix.l2_opNorm_mulVec P X
  have h1 := real_inner_le_norm X ((EuclideanSpace.equiv (Fin q) ℝ).symm (P *ᵥ X.ofLp))
  have e1 : inner ℝ X ((EuclideanSpace.equiv (Fin q) ℝ).symm (P *ᵥ X.ofLp)) = x ⬝ᵥ (P *ᵥ x) := by
    simp [X, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have e2 : ‖X‖ * ‖X‖ = x ⬝ᵥ x := by
    rw [← real_inner_self_eq_norm_mul_norm, EuclideanSpace.inner_eq_star_dotProduct]
    simp [X]
  have hn : 0 ≤ ‖X‖ := norm_nonneg _
  calc x ⬝ᵥ (P *ᵥ x) ≤ ‖X‖ * ‖(EuclideanSpace.equiv (Fin q) ℝ).symm (P *ᵥ X.ofLp)‖ := e1 ▸ h1
    _ ≤ ‖X‖ * (‖P‖ * ‖X‖) := mul_le_mul_of_nonneg_left h2 hn
    _ = ‖P‖ * (x ⬝ᵥ x) := by rw [← e2]; ring


lemma Qshift {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.IsSymm) :
    (Q + ‖Q‖ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · refine Matrix.IsHermitian.ext (fun u v => ?_)
    have := congrFun (congrFun hQ u) v
    simp only [Matrix.transpose_apply] at this
    simp [Matrix.add_apply, Matrix.one_apply, this, eq_comm]
  · have h := quad_le_norm (-Q) x
    rw [norm_neg] at h
    simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul, Matrix.neg_mulVec, dotProduct_neg] at h ⊢
    linarith

theorem solution {n : ℕ} (G : SimpleGraph (Fin n))
    (B Q P : Matrix (Fin n) (Fin n) ℝ) (δ Λ Δ : ℝ) (k : ℕ)
    (hdecomp : adjacency G = B + Q + P) (hQ : Q.IsSymm)
    (hP : ∀ i j, 0 ≤ P i j) (hδ : 0 < δ) (hΛ : 0 ≤ Λ)
    (hB : (B - Matrix.of (fun _ _ => δ) + Λ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (hΔ : 0 < Δ) :
    thetaPrime G k Δ ≤ (Λ + spectralNorm Q) / δ + 2 * Real.sqrt (2 * Δ / δ) := by
  classical
  have hQn : 0 ≤ spectralNorm Q := norm_nonneg _
  have hr := Real.sq_sqrt (show 0 ≤ 2 * Δ / δ by positivity)
  have hr0 := Real.sqrt_nonneg (2 * Δ / δ)
  set r := Real.sqrt (2 * Δ / δ)
  have hc : 0 ≤ (Λ + spectralNorm Q) / δ := by positivity
  apply Real.sSup_le _ (by positivity)
  rintro z ⟨M, hM, rfl⟩
  obtain ⟨hMp, h00, hdiag, hnn, -, hedge⟩ := hM
  set s := mass M with hs
  set T := ∑ v, ∑ w, M (some v) (some w) with hT
  have hsym : ∀ v, M (some v) none = M none (some v) := by
    intro v; have := hMp.1.apply none (some v); simpa using this
  -- T ≥ s^2
  have hTs : s ^ 2 ≤ T := by
    let u : Option (Fin n) → ℝ := fun o => match o with | none => -s | some _ => 1
    have hq := hMp.dotProduct_mulVec_nonneg u
    have e1 : ∑ v, M none (some v) = s := by
      rw [hs, mass]; exact Finset.sum_congr rfl (fun v _ => hdiag v)
    have : star u ⬝ᵥ (M *ᵥ u) = s^2 - 2*s*s + T := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_option, star_trivial, u]
      simp only [hsym, mul_one, one_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, e1, h00, hT]
      ring
    linarith
  have hMV : (M.submatrix some some).PosSemidef := hMp.submatrix some
  have hBs := psd_entry_sum hB hMV
  have hQs := psd_entry_sum (Qshift Q hQ) hMV
  have hPs : 0 ≤ ∑ v, ∑ w, P v w * M (some v) (some w) :=
    Finset.sum_nonneg (fun v _ => Finset.sum_nonneg (fun w _ => mul_nonneg (hP v w) (hnn v w)))
  have eB : ∑ v, ∑ w, ((B - Matrix.of (fun _ _ => δ) + Λ • (1 : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) v w *
      (M.submatrix some some) v w = ∑ v, ∑ w, B v w * M (some v) (some w) - δ * T + Λ * s := by
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.submatrix_apply, smul_eq_mul, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, hT, hs, mass,
      Finset.mul_sum]
  have eQ : ∑ v, ∑ w, ((Q + ‖Q‖ • (1 : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) v w *
      (M.submatrix some some) v w = ∑ v, ∑ w, Q v w * M (some v) (some w) + spectralNorm Q * s := by
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.submatrix_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, hs, mass,
      Finset.mul_sum, SmoothedPlanted.FFK.spectralNorm]
  have eA : (∑ v, ∑ w, if G.Adj v w then M (some v) (some w) else 0) =
      ∑ v, ∑ w, (B v w + Q v w + P v w) * M (some v) (some w) := by
    refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w _ => ?_))
    have := congrFun (congrFun hdecomp v) w
    simp only [Matrix.add_apply] at this
    rw [← this, adjacency]
    split_ifs <;> simp
  rw [eB] at hBs; rw [eQ] at hQs
  simp only [add_mul, Finset.sum_add_distrib] at eA
  have hE : δ * s ^ 2 - (Λ + spectralNorm Q) * s ≤ 2 * Δ := by
    have : δ * s^2 ≤ δ * T := mul_le_mul_of_nonneg_left hTs hδ.le
    linarith
  have s0 : 0 ≤ s := Finset.sum_nonneg (fun v _ => hnn v v)
  by_contra hcon
  push_neg at hcon
  set c := (Λ + spectralNorm Q) / δ
  have hcδ : c * δ = Λ + spectralNorm Q := by simp only [c]; field_simp
  have hrδ : r ^ 2 * δ = 2 * Δ := by rw [hr]; field_simp
  have h1 : δ * s - (Λ + spectralNorm Q) > 2 * r * δ := by nlinarith
  have h2 : s * (δ * s - (Λ + spectralNorm Q)) ≥ 2 * r * (2 * r * δ) := by nlinarith
  nlinarith
