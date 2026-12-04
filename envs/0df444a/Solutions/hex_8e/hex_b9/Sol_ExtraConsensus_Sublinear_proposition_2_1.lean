-- Prove2me | solution 1 for ExtraConsensus.Sublinear.proposition_2_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:44:05.80583+00:00
-- url     : https://prove2.me/submissions/c21022b8-4203-4f21-a9b3-f071660a2d88

import Mathlib
import Definitions.hex_58.hex_07.Def_ExtraConsensus_Sublinear_Model

open Matrix ExtraConsensus.Sublinear

lemma convex_first_order {p : ℕ} (g : EuclideanSpace ℝ (Fin p) → ℝ)
    (hc : ConvexOn ℝ Set.univ g) (hd : Differentiable ℝ g) (x y : EuclideanSpace ℝ (Fin p)) :
    g x + inner ℝ (gradient g x) (y - x) ≤ g y := by
  set φ : ℝ → ℝ := fun t => g (AffineMap.lineMap x y t) with hφ
  have hφc : ConvexOn ℝ Set.univ φ := hc.comp_affineMap (AffineMap.lineMap x y)
  have hL : HasDerivAt (fun t : ℝ => (AffineMap.lineMap x y t : EuclideanSpace ℝ (Fin p)))
      (y - x) 0 := by
    have := ((hasDerivAt_id (0:ℝ)).smul_const (y - x)).add_const x
    simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] using this
  have hG : HasFDerivAt g (InnerProductSpace.toDual ℝ _ (gradient g x)) x :=
    hasGradientAt_iff_hasFDerivAt.mp (hd x).hasGradientAt
  have hD : HasDerivAt φ (inner ℝ (gradient g x) (y - x)) 0 := by
    have h0 : (AffineMap.lineMap x y (0:ℝ) : EuclideanSpace ℝ (Fin p)) = x := by simp
    have := (h0 ▸ hG).comp_hasDerivAt (0:ℝ) hL
    rw [InnerProductSpace.toDual_apply_apply, h0] at this
    exact this
  have := hφc.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one hD
  rw [slope_def_field] at this
  simp only [hφ, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, sub_zero,
    div_one] at this
  linarith

theorem solution {n p : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (hnull : ∀ v : Fin n → ℝ, (1 - W) *ᵥ v = 0 ↔ ∃ c : ℝ, v = fun _ => c)
    (hconv : ∀ i, ConvexOn ℝ Set.univ (f i)) (hdiff : ∀ i, Differentiable ℝ (f i))
    (xs : Stack n p) (hcons : mix W xs = xs) (hopt : ∑ i, gradient (f i) (xs i) = 0) :
    (∀ i j, xs i = xs j) ∧ ∀ i, ∀ y, fbar f (xs i) ≤ fbar f y := by
  have hc : ∀ i j, xs i = xs j := by
    intro i j
    ext k
    obtain ⟨c, hc⟩ := (hnull (fun l => xs l k)).mp (by
      funext l
      have := congrArg (fun z => z l k) hcons
      simp only [mix, WithLp.ofLp_sum, PiLp.smul_apply, smul_eq_mul, Finset.sum_apply] at this
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib,
        Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        if_true, this, sub_self])
    exact (congrFun hc i).trans (congrFun hc j).symm
  refine ⟨hc, fun i y => ?_⟩
  unfold fbar
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hsum : ∑ j, (f j (xs i) + inner ℝ (gradient (f j) (xs i)) (y - xs i)) ≤ ∑ j, f j y :=
    Finset.sum_le_sum fun j _ => convex_first_order _ (hconv j) (hdiff j) _ _
  rw [Finset.sum_add_distrib, ← sum_inner] at hsum
  have : ∑ j, gradient (f j) (xs i) = 0 := by
    rw [← hopt]; exact Finset.sum_congr rfl fun j _ => by rw [hc j i]
  rw [this, inner_zero_left, add_zero] at hsum
  exact hsum
