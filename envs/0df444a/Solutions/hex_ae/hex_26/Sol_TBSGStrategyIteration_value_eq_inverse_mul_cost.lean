-- Prove2me | solution 1 for TBSGStrategyIteration.value_eq_inverse_mul_cost
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T21:28:07.0714+00:00
-- url     : https://prove2.me/submissions/3cc5610f-ae0b-4d33-aec2-9d2f492f9809

import Mathlib
import Definitions.hex_ee.hex_d2.Def_TBSGStrategyIteration_value

open TBSGStrategyIteration

/-- `|(P_π^k w) i| ≤ ∑ |w j|`, since `P_π` is row stochastic. -/
lemma tbsg_pow_mulVec_abs_le {S A : Type*} [Fintype S] [DecidableEq S]
    {G : Game S A} (π : Profile G) (w : S → ℝ) (k : ℕ) (i : S) :
    |(π.transMat ^ k).mulVec w i| ≤ ∑ j, |w j| := by
  have hM : ∀ i j, 0 ≤ π.transMat i j := fun i j => G.P_nonneg _ _
  induction k generalizing i with
  | zero =>
    simpa using Finset.single_le_sum (f := fun j => |w j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    calc |π.transMat.mulVec ((π.transMat ^ k).mulVec w) i|
        ≤ ∑ j, π.transMat i j * |(π.transMat ^ k).mulVec w j| := by
          simp only [Matrix.mulVec, dotProduct]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (hM i j)]
      _ ≤ ∑ j, π.transMat i j * ∑ j, |w j| := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (ih j) (hM i j)
      _ = ∑ j, |w j| := by rw [← Finset.sum_mul]; simp [Profile.transMat, G.P_sum_one]

/-- The series `∑ γ^k P_π^k w` defining a value vector is summable for every `w`. -/
lemma tbsg_summable {S A : Type*} [Fintype S] [DecidableEq S]
    {G : Game S A} (π : Profile G) (w : S → ℝ) :
    Summable fun k : ℕ => G.γ ^ k • (π.transMat ^ k).mulVec w := by
  refine Pi.summable.2 fun i => ?_
  refine Summable.of_norm_bounded (g := fun k => G.γ ^ k * ∑ j, |w j|)
    ((summable_geometric_of_lt_one G.γ_pos.le G.γ_lt_one).mul_right _) fun k => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
    abs_of_pos (pow_pos G.γ_pos k)]
  exact mul_le_mul_of_nonneg_left (tbsg_pow_mulVec_abs_le π w k i) (pow_pos G.γ_pos k).le

/-- `I − γP_π` is injective: `x = γ P_π x` forces `x = 0`. -/
lemma tbsg_det_ne_zero {S A : Type*} [Fintype S] [DecidableEq S]
    {G : Game S A} (π : Profile G) : (1 - G.γ • π.transMat).det ≠ 0 := by
  intro hdet
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  apply hx0
  rcases isEmpty_or_nonempty S with hS | hS
  · funext i; exact isEmptyElim i
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |x j|) Finset.univ_nonempty
  have hfix : ∀ j, x j = G.γ * π.transMat.mulVec x j := fun j => by
    have := congrFun hx j
    simp [Matrix.sub_mulVec, Matrix.smul_mulVec] at this
    linarith
  have hle : |x i| ≤ G.γ * |x i| := by
    nth_rewrite 1 [hfix i]
    rw [abs_mul, abs_of_pos G.γ_pos]
    refine mul_le_mul_of_nonneg_left ?_ G.γ_pos.le
    calc |π.transMat.mulVec x i| ≤ ∑ j, π.transMat i j * |x j| := by
          simp only [Matrix.mulVec, dotProduct]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (show 0 ≤ π.transMat i j from G.P_nonneg _ _)]
      _ ≤ ∑ j, π.transMat i j * |x i| := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ j)) (show 0 ≤ π.transMat i j from G.P_nonneg _ _)
      _ = |x i| := by rw [← Finset.sum_mul]; simp [Profile.transMat, G.P_sum_one]
  have hxi : |x i| = 0 := by
    have := G.γ_lt_one
    nlinarith [abs_nonneg (x i)]
  funext j
  have := hi j (Finset.mem_univ j)
  rw [hxi] at this
  simpa using abs_nonpos_iff.1 this

theorem solution {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (G : Game S A) (π : Profile G) :
    TBSGStrategyIteration.value G π = (1 - G.γ • π.transMat)⁻¹.mulVec π.costVec := by
  set M := π.transMat
  set v := value G π
  have hs := tbsg_summable π π.costVec
  have hv : v = ∑' k : ℕ, G.γ ^ k • (M ^ k).mulVec π.costVec := rfl
  -- `v = c + γ P v`
  have hMv : M.mulVec v = ∑' k : ℕ, G.γ ^ k • (M ^ (k + 1)).mulVec π.costVec := by
    rw [hv]
    have := (Matrix.mulVecLin M).toContinuousLinearMap.map_tsum hs
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply] at this
    rw [this]
    congr 1; funext k
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ']
  have hshift : G.γ • ∑' k : ℕ, G.γ ^ k • (M ^ (k + 1)).mulVec π.costVec
      = ∑' k : ℕ, G.γ ^ (k + 1) • (M ^ (k + 1)).mulVec π.costVec := by
    rw [← tsum_const_smul'']
    congr 1; funext k
    rw [smul_smul, ← pow_succ']
  have hfix : (1 - G.γ • M).mulVec v = π.costVec := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hMv, hshift]
    conv_lhs => arg 1; rw [hv, hs.tsum_eq_zero_add]
    simp only [pow_zero, one_smul, Matrix.one_mulVec]
    exact add_sub_cancel_right _ _
  have hdet : IsUnit (1 - G.γ • M).det := isUnit_iff_ne_zero.2 (tbsg_det_ne_zero π)
  rw [← hfix, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
