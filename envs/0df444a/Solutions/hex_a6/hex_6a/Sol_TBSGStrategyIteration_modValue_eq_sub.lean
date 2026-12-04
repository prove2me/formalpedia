-- Prove2me | solution 1 for TBSGStrategyIteration.modValue_eq_sub
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T17:29:34.666804+00:00
-- url     : https://prove2.me/submissions/91dfb48d-0507-4528-a9bd-adb22f3bdb93

import Mathlib
import Definitions.hex_3f.hex_e5.Def_TBSGStrategyIteration_modCost

open TBSGStrategyIteration

theorem solution {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (G : Game S A) (π' π : Profile G) :
    modValue G π π' = value G π' - value G π := by
  set M := π'.transMat
  have hM : ∀ i j, 0 ≤ M i j := fun i j => G.P_nonneg _ _
  -- `|(M^k w) i| ≤ ∑ |w j|` since `M` is row stochastic
  have hbd : ∀ (w : S → ℝ) (k : ℕ) (i : S), |(M ^ k).mulVec w i| ≤ ∑ j, |w j| := by
    intro w k
    induction k with
    | zero =>
      intro i
      simpa using Finset.single_le_sum (f := fun j => |w j|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ i)
    | succ k ih =>
      intro i
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      calc |M.mulVec ((M ^ k).mulVec w) i|
          ≤ ∑ j, M i j * |(M ^ k).mulVec w j| := by
            simp only [Matrix.mulVec, dotProduct]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [abs_mul, abs_of_nonneg (hM i j)]
        _ ≤ ∑ j, M i j * ∑ j, |w j| := Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (ih j) (hM i j)
        _ = ∑ j, |w j| := by rw [← Finset.sum_mul]; simp [M, Profile.transMat, G.P_sum_one]
  have hsum : ∀ w : S → ℝ, Summable fun k : ℕ => G.γ ^ k • (M ^ k).mulVec w := by
    intro w
    refine Pi.summable.2 fun i => ?_
    refine Summable.of_norm_bounded (g := fun k => G.γ ^ k * ∑ j, |w j|)
      ((summable_geometric_of_lt_one G.γ_pos.le G.γ_lt_one).mul_right _) fun k => ?_
    simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (pow_pos G.γ_pos k)]
    exact mul_le_mul_of_nonneg_left (hbd w k i) (pow_pos G.γ_pos k).le
  set v := value G π
  set u : S → ℝ := fun i => G.γ * M.mulVec v i - v i
  -- the modified costs along `π'` are `c_{π'} + γ M v − v`
  have hd : (fun i => modCost G π (π'.act i)) = (fun i => G.c (π'.act i)) + u := by
    funext i
    have hs : G.src (π'.act i) = i := by
      unfold Profile.act; split_ifs <;> simp [Strat1.act_mem, Strat2.act_mem]
    simp [modCost, hs, u, M, Profile.transMat, Matrix.mulVec, dotProduct, v]; ring
  -- telescoping: `∑ γ^k M^k (γ M v − v) = −v`
  have htel : HasSum (fun k : ℕ => G.γ ^ k • (M ^ k).mulVec u) (-v) := by
    refine ((hsum u).hasSum_iff_tendsto_nat).2 ?_
    have hpart : ∀ N, ∑ k ∈ Finset.range N, G.γ ^ k • (M ^ k).mulVec u
        = G.γ ^ N • (M ^ N).mulVec v - v := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have : u = G.γ • M.mulVec v - v := by funext i; simp [u]
        rw [this, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ,
          smul_sub, smul_smul, ← pow_succ]
        abel
    simp_rw [hpart]
    have h0 : Filter.Tendsto (fun N => G.γ ^ N • (M ^ N).mulVec v) Filter.atTop (nhds 0) :=
      (hsum v).tendsto_atTop_zero
    simpa using h0.sub_const v
  unfold modValue valueWith
  rw [hd]
  simp_rw [Matrix.mulVec_add, smul_add]
  rw [(hsum _).tsum_add (hsum u), htel.tsum_eq, sub_eq_add_neg]
  rfl
