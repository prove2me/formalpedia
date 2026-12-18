-- Prove2me | solution 1 for QMAQCMASpecForr.claim_12_12
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:34:54.15846+00:00
-- url     : https://prove2.me/submissions/ad063341-ea14-4b20-ae20-56f8e3ed365d

import Mathlib
import Definitions.hex_fe.hex_c5.Def_QMAQCMASpecForr_Poly

set_option autoImplicit false

open QMAQCMASpecForr
open scoped BigOperators ComplexOrder
open Matrix Classical Polynomial

namespace Claim1212Proof

lemma genBinom_eq_choose (a : ℝ) (k : ℕ) : genBinom a k = Ring.choose a k := by
  rw [Ring.choose_eq_smul, ← aeval_eq_smeval, aeval_def, eval₂_eq_eval_map, descPochhammer_map,
    descPochhammer_eval_eq_prod_range, genBinom, smul_eq_mul, div_eq_inv_mul]

lemma genBinom_succ (a : ℝ) (k : ℕ) : genBinom a (k + 1) = genBinom a k * ((a - k) / (k + 1)) := by
  unfold genBinom
  rw [Finset.prod_range_succ, Nat.factorial_succ]
  push_cast
  field_simp

lemma abs_genBinom_half_le (k : ℕ) : |genBinom (1 / 2) k| ≤ 1 := by
  induction k with
  | zero => simp [genBinom]
  | succ k ih =>
    rw [genBinom_succ, abs_mul]
    have h : |((1 / 2 : ℝ) - k) / (k + 1)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < k + 1), div_le_one (by positivity)]
      rw [abs_le]
      constructor <;> linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    calc |genBinom (1 / 2) k| * |((1 / 2 : ℝ) - k) / (k + 1)| ≤ 1 * 1 :=
          mul_le_mul ih h (abs_nonneg _) zero_le_one
      _ = 1 := by ring

/-- The binomial series of `√(1 − w)`. -/
lemma hasSum_sqrt (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w < 1) :
    HasSum (fun k : ℕ => genBinom (1 / 2) k * (-w) ^ k) (Real.sqrt (1 - w)) := by
  have hf := Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (1 / 2 : ℝ))
  have hy : (-w : ℝ) ∈ EMetric.ball (0 : ℝ) 1 := by
    show edist (-w) (0 : ℝ) < 1
    rw [edist_dist, Real.dist_eq, sub_zero, abs_neg, abs_of_nonneg hw0]
    exact ENNReal.ofReal_lt_one.mpr hw1
  have h := hf.hasSum hy
  have hfun : (fun n => (binomialSeries ℝ (1 / 2 : ℝ) n) fun _ => (-w : ℝ)) =
      fun k : ℕ => genBinom (1 / 2) k * (-w) ^ k := by
    funext k
    rw [binomialSeries_apply, genBinom_eq_choose, smul_eq_mul]
    congr 1
    simp [List.prod_ofFn]
  rw [hfun, zero_add] at h
  rw [Real.sqrt_eq_rpow, show (1 - w) = 1 + -w by ring]
  exact h


lemma tsqrt_eval (d : ℕ) (s : ℝ) :
    (tsqrt d).eval s = ∑ k ∈ Finset.range (d + 1), genBinom (1 / 2) k * (-(s / 2)) ^ k := by
  unfold tsqrt
  rw [eval_finset_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [eval_mul, eval_C, eval_pow, eval_X, mul_assoc, ← mul_pow]
  congr 2
  ring

lemma tsqrt_err (d : ℕ) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |Real.sqrt (1 - s / 2) - (tsqrt d).eval s| ≤ (1 / 2) ^ d := by
  have h := hasSum_sqrt (s / 2) (by positivity) (by linarith)
  have htail := (hasSum_nat_add_iff' (d + 1)).mpr h
  rw [tsqrt_eval]
  set f : ℕ → ℝ := fun k => genBinom (1 / 2) k * (-(s / 2)) ^ k with hf
  have hg : HasSum (fun k : ℕ => ((1 : ℝ) / 2) ^ (d + 1) * ((1 : ℝ) / 2) ^ k)
      (((1 : ℝ) / 2) ^ (d + 1) * 2) := hasSum_geometric_two.mul_left _
  have hbound : ∀ k : ℕ, |f (k + (d + 1))| ≤ ((1 : ℝ) / 2) ^ (d + 1) * ((1 : ℝ) / 2) ^ k := by
    intro k
    simp only [hf]
    rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ s / 2)]
    have h1 := abs_genBinom_half_le (k + (d + 1))
    have h2 : (s / 2) ^ (k + (d + 1)) ≤ (1 / 2 : ℝ) ^ (k + (d + 1)) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    calc |genBinom (1 / 2) (k + (d + 1))| * (s / 2) ^ (k + (d + 1))
        ≤ 1 * (1 / 2 : ℝ) ^ (k + (d + 1)) :=
          mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = ((1 : ℝ) / 2) ^ (d + 1) * ((1 : ℝ) / 2) ^ k := by ring
  have hle1 := hasSum_le (fun k => le_trans (le_abs_self _) (hbound k)) htail hg
  have hle2 := hasSum_le (fun k => le_trans (neg_le_abs _) (hbound k)) htail.neg hg
  rw [abs_le]
  constructor
  · have : ((1 : ℝ) / 2) ^ (d + 1) * 2 = (1 / 2) ^ d := by ring
    linarith
  · have : ((1 : ℝ) / 2) ^ (d + 1) * 2 = (1 / 2) ^ d := by ring
    linarith

lemma kappa_pos : 0 < kappa := by unfold kappa; norm_num

lemma pPoly_true_eval (d : ℕ) (t : ℝ) :
    (pPoly d true).eval t = Real.sqrt 2 * t * (tsqrt d).eval (t ^ 2) := by
  unfold pPoly
  simp only [if_true, eval_mul, eval_C, eval_X, eval_comp, eval_pow]

lemma pPoly_false_eval (d : ℕ) (t : ℝ) : (pPoly d false).eval t = 1 - t ^ 2 := by
  unfold pPoly
  simp

lemma e1_err (d : ℕ) (γ : ℝ) (hγ : 0 ≤ γ) :
    |e1 γ - (pPoly d true).eval (Real.exp (-(kappa / 2) * γ))| ≤ Real.sqrt 2 * (1 / 2) ^ d := by
  set t := Real.exp (-(kappa / 2) * γ) with ht
  have ht0 : 0 < t := Real.exp_pos _
  have ht1 : t ≤ 1 := by
    rw [ht, Real.exp_le_one_iff]
    have := kappa_pos
    nlinarith
  have hs : Real.exp (-kappa * γ) = t ^ 2 := by
    rw [ht, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hs0 : 0 ≤ t ^ 2 := by positivity
  have hs1 : t ^ 2 ≤ 1 := by nlinarith
  have he1 : e1 γ = t * Real.sqrt 2 * Real.sqrt (1 - t ^ 2 / 2) := by
    unfold e1
    rw [hs]
    have : t ^ 2 * (2 - t ^ 2) = t ^ 2 * (2 * (1 - t ^ 2 / 2)) := by ring
    rw [this, Real.sqrt_mul hs0, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_sq ht0.le]
    ring
  rw [he1, pPoly_true_eval]
  have hrw : t * Real.sqrt 2 * Real.sqrt (1 - t ^ 2 / 2) - Real.sqrt 2 * t * (tsqrt d).eval (t ^ 2) =
      (Real.sqrt 2 * t) * (Real.sqrt (1 - t ^ 2 / 2) - (tsqrt d).eval (t ^ 2)) := by ring
  rw [hrw, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt 2 * t)]
  have herr := tsqrt_err d (t ^ 2) hs0 hs1
  have hsq : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  calc Real.sqrt 2 * t * |Real.sqrt (1 - t ^ 2 / 2) - (tsqrt d).eval (t ^ 2)|
      ≤ Real.sqrt 2 * 1 * (1 / 2) ^ d := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left ht1 hsq) herr (abs_nonneg _)
        positivity
    _ = Real.sqrt 2 * (1 / 2) ^ d := by ring

lemma e0_eq (d : ℕ) (γ : ℝ) :
    e0 γ = (pPoly d false).eval (Real.exp (-(kappa / 2) * γ)) := by
  rw [pPoly_false_eval, e0, ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

lemma eFun_abs_le (x : Bool) (γ : ℝ) (hγ : 0 ≤ γ) : |eFun x γ| ≤ 1 := by
  have hk := kappa_pos
  have hs0 : 0 < Real.exp (-kappa * γ) := Real.exp_pos _
  have hs1 : Real.exp (-kappa * γ) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  cases x
  · simp only [eFun, Bool.false_eq_true, if_false, e0]
    rw [abs_le]
    constructor <;> linarith
  · simp only [eFun, if_true, e1]
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
    nlinarith


section MatrixPart

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma conj_pow (Um D : Matrix ι ι ℂ) (h1 : star Um * Um = 1) (h2 : Um * star Um = 1) (k : ℕ) :
    (Um * D * star Um) ^ k = Um * D ^ k * star Um := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.mul_one, h2]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc Um * D ^ k * star Um * (Um * D * star Um)
        = Um * D ^ k * (star Um * Um) * D * star Um := by simp only [Matrix.mul_assoc]
      _ = Um * (D ^ k * D) * star Um := by rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]

lemma polyOp_conj (p : ℝ[X]) (Um D : Matrix ι ι ℂ) (h1 : star Um * Um = 1)
    (h2 : Um * star Um = 1) :
    polyOp p (Um * D * star Um) = Um * polyOp p D * star Um := by
  unfold polyOp
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [conj_pow Um D h1 h2, Matrix.mul_smul, Matrix.smul_mul]

lemma polyOp_diagonal (p : ℝ[X]) (c : ι → ℝ) :
    polyOp p (diagonal fun i => ((c i : ℝ) : ℂ)) = diagonal fun i => ((p.eval (c i) : ℝ) : ℂ) := by
  unfold polyOp
  rw [aeval_eq_sum_range]
  ext i j
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, diagonal_pow, diagonal_apply]
  split_ifs with h
  · rw [eval_eq_sum_range]
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    rw [Algebra.smul_def]
    simp
  · simp

lemma expHalf_conj (Um D : Matrix ι ι ℂ) (h1 : star Um * Um = 1) (h2 : Um * star Um = 1) :
    expHalf (Um * D * star Um) = Um * NormedSpace.exp (-((kappa / 2 : ℝ) : ℂ) • D) * star Um := by
  unfold expHalf
  have hinv : Um⁻¹ = star Um := Matrix.inv_eq_left_inv h1
  have hunit : IsUnit Um := ⟨⟨Um, star Um, h2, h1⟩, rfl⟩
  have hs : (-((kappa / 2 : ℝ) : ℂ)) • (Um * D * star Um) =
      Um * ((-((kappa / 2 : ℝ) : ℂ)) • D) * star Um := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [hs, ← hinv, Matrix.exp_conj _ _ hunit]


lemma exp_diag (c : ι → ℝ) :
    NormedSpace.exp (-((kappa / 2 : ℝ) : ℂ) • diagonal fun i => ((c i : ℝ) : ℂ)) =
      diagonal fun i => ((Real.exp (-(kappa / 2) * c i) : ℝ) : ℂ) := by
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp, Pi.smul_apply, smul_eq_mul, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  push_cast
  ring_nf

open scoped Matrix.Norms.L2Operator in
lemma norm_one_le' : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  simp

open scoped Matrix.Norms.L2Operator in
lemma norm_conj_le (Um D : Matrix ι ι ℂ) (hU : Um ∈ Matrix.unitaryGroup ι ℂ) :
    ‖Um * D * star Um‖ ≤ ‖D‖ := by
  have hn : ∀ A : Matrix ι ι ℂ, A ∈ Matrix.unitaryGroup ι ℂ → ‖A‖ ≤ 1 := by
    intro A hA
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hA
    have h := Matrix.l2_opNorm_conjTranspose_mul_self A
    rw [hA] at h
    nlinarith [norm_nonneg A, (norm_one_le' : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1)]
  have h1 := hn Um hU
  have h2 := hn (star Um) (Unitary.star_mem hU)
  calc ‖Um * D * star Um‖ ≤ ‖Um * D‖ * ‖star Um‖ := norm_mul_le _ _
    _ ≤ (‖Um‖ * ‖D‖) * 1 := mul_le_mul (norm_mul_le _ _) h2 (norm_nonneg _) (by positivity)
    _ ≤ (1 * ‖D‖) * 1 := by
        apply mul_le_mul_of_nonneg_right _ zero_le_one
        exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = ‖D‖ := by ring

open scoped Matrix.Norms.L2Operator in
lemma norm_diag_le (v : ι → ℝ) (C : ℝ) (hC : 0 ≤ C) (hv : ∀ i, |v i| ≤ C) :
    ‖(diagonal fun i => ((v i : ℝ) : ℂ))‖ ≤ C := by
  rw [Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg hC).mpr
  intro i
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hv i

open scoped Matrix.Norms.L2Operator in
/-- The two estimates for one factor. -/
lemma factor_bounds (x : Bool) (d : ℕ) (W : Matrix ι ι ℂ) (hW : W.PosSemidef) :
    ‖eOp x W‖ ≤ 1 ∧
      ‖eOp x W - polyOp (pPoly d x) (expHalf W)‖ ≤ Real.sqrt 2 * (1 / 2) ^ d := by
  have hH : W.IsHermitian := hW.1
  set Um : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ) with hUm
  have hUmem : Um ∈ Matrix.unitaryGroup ι ℂ := hH.eigenvectorUnitary.2
  have h1 : star Um * Um = 1 := Unitary.coe_star_mul_self _
  have h2 : Um * star Um = 1 := Unitary.coe_mul_star_self _
  set lam : ι → ℝ := hH.eigenvalues with hlam
  have hlam0 : ∀ i, 0 ≤ lam i := fun i => hW.eigenvalues_nonneg i
  have hspec : W = Um * (diagonal fun i => ((lam i : ℝ) : ℂ)) * star Um := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
    rfl
  have heOp : eOp x W = Um * (diagonal fun i => ((eFun x (lam i) : ℝ) : ℂ)) * star Um := by
    rw [eOp, hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    rfl
  have hpoly : polyOp (pPoly d x) (expHalf W) =
      Um * (diagonal fun i => (((pPoly d x).eval (Real.exp (-(kappa / 2) * lam i)) : ℝ) : ℂ)) *
        star Um := by
    rw [hspec, expHalf_conj Um _ h1 h2, exp_diag, polyOp_conj _ Um _ h1 h2, polyOp_diagonal]
  constructor
  · rw [heOp]
    refine le_trans (norm_conj_le Um _ hUmem) ?_
    exact norm_diag_le _ 1 zero_le_one (fun i => eFun_abs_le x (lam i) (hlam0 i))
  · rw [heOp, hpoly, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    refine le_trans (norm_conj_le Um _ hUmem) ?_
    have : (fun i => ((eFun x (lam i) : ℝ) : ℂ) -
        (((pPoly d x).eval (Real.exp (-(kappa / 2) * lam i)) : ℝ) : ℂ)) =
        fun i => (((eFun x (lam i) - (pPoly d x).eval (Real.exp (-(kappa / 2) * lam i))) : ℝ) : ℂ) := by
      funext i
      push_cast
      ring
    rw [this]
    apply norm_diag_le _ _ (by positivity)
    intro i
    cases x
    · simp only [eFun, Bool.false_eq_true, if_false]
      rw [← e0_eq, sub_self, abs_zero]
      positivity
    · simp only [eFun, if_true]
      exact e1_err d (lam i) (hlam0 i)


lemma oprod_succ {T : ℕ} (X : Fin (T + 1) → Matrix ι ι ℂ) :
    oprod X = X 0 * oprod (fun i : Fin T => X i.succ) := by
  unfold oprod
  rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
  rfl

lemma oprod_zero (X : Fin 0 → Matrix ι ι ℂ) : oprod X = 1 := by
  unfold oprod
  simp

open scoped Matrix.Norms.L2Operator in
lemma oprod_norm_le {T : ℕ} (B : Fin T → Matrix ι ι ℂ) (b : ℝ) (hb : 1 ≤ b)
    (hB : ∀ i, ‖B i‖ ≤ b) : ‖oprod B‖ ≤ b ^ T := by
  induction T with
  | zero =>
    rw [oprod_zero, pow_zero]
    exact norm_one_le'
  | succ T ih =>
    rw [oprod_succ, pow_succ']
    calc ‖B 0 * oprod (fun i : Fin T => B i.succ)‖
        ≤ ‖B 0‖ * ‖oprod (fun i : Fin T => B i.succ)‖ := norm_mul_le _ _
      _ ≤ b * b ^ T := mul_le_mul (hB 0) (ih _ (fun i => hB i.succ)) (norm_nonneg _)
          (by linarith)

open scoped Matrix.Norms.L2Operator in
lemma oprod_sub_le {T : ℕ} (A B : Fin T → Matrix ι ι ℂ) (b δ : ℝ) (hb : 1 ≤ b) (hδ : 0 ≤ δ)
    (hA : ∀ i, ‖A i‖ ≤ 1) (hB : ∀ i, ‖B i‖ ≤ b) (hAB : ∀ i, ‖A i - B i‖ ≤ δ) :
    ‖oprod A - oprod B‖ ≤ T * b ^ T * δ := by
  induction T with
  | zero =>
    rw [oprod_zero, oprod_zero, sub_self, norm_zero]
    simp
  | succ T ih =>
    rw [oprod_succ A, oprod_succ B]
    set PA := oprod (fun i : Fin T => A i.succ)
    set PB := oprod (fun i : Fin T => B i.succ)
    have hPB : ‖PB‖ ≤ b ^ T := oprod_norm_le _ b hb (fun i => hB i.succ)
    have hih : ‖PA - PB‖ ≤ T * b ^ T * δ :=
      ih _ _ (fun i => hA i.succ) (fun i => hB i.succ) (fun i => hAB i.succ)
    have hdecomp : A 0 * PA - B 0 * PB = A 0 * (PA - PB) + (A 0 - B 0) * PB := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      abel
    rw [hdecomp]
    have hbT : b ^ T ≤ b ^ (T + 1) := pow_le_pow_right₀ hb (Nat.le_succ T)
    have hbT0 : 0 ≤ b ^ T := by positivity
    calc ‖A 0 * (PA - PB) + (A 0 - B 0) * PB‖
        ≤ ‖A 0 * (PA - PB)‖ + ‖(A 0 - B 0) * PB‖ := norm_add_le _ _
      _ ≤ ‖A 0‖ * ‖PA - PB‖ + ‖A 0 - B 0‖ * ‖PB‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ 1 * (T * b ^ T * δ) + δ * b ^ T :=
          add_le_add (mul_le_mul (hA 0) hih (norm_nonneg _) zero_le_one)
            (mul_le_mul (hAB 0) hPB (norm_nonneg _) hδ)
      _ = (T + 1) * b ^ T * δ := by ring
      _ ≤ (T + 1) * b ^ (T + 1) * δ := by
          apply mul_le_mul_of_nonneg_right _ hδ
          apply mul_le_mul_of_nonneg_left hbT
          positivity
      _ = ((T + 1 : ℕ) : ℝ) * b ^ (T + 1) * δ := by push_cast; ring

lemma half_pow_dpp_le (T : ℕ) (hT : 1 ≤ T) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    (1 / 2 : ℝ) ^ (dpp T ε) ≤ ε / (16 * T) := by
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  set L := Real.log T + Real.log (1 / ε) with hL
  have hL0 : 0 ≤ L := by
    have h1 : 0 ≤ Real.log T := Real.log_nonneg hT'
    have h2 : 0 ≤ Real.log (1 / ε) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hε]
      linarith
    linarith
  have hd : 4 + 3 / 2 * L ≤ (dpp T ε : ℝ) := Nat.le_ceil _
  have hln := Real.log_two_gt_d9
  have hln0 : 0 < Real.log 2 := by linarith
  have hkey : 4 * Real.log 2 + L ≤ (dpp T ε : ℝ) * Real.log 2 := by
    have : (4 + 3 / 2 * L) * Real.log 2 ≤ (dpp T ε : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hd hln0.le
    nlinarith
  have h2d : (2 : ℝ) ^ (dpp T ε) = Real.exp ((dpp T ε : ℝ) * Real.log 2) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  have hexp : Real.exp (4 * Real.log 2 + L) = 16 * T * (1 / ε) := by
    rw [hL, Real.exp_add, Real.exp_add, Real.exp_log hTpos, Real.exp_log (by positivity),
      show 4 * Real.log 2 = Real.log (2 ^ 4) by rw [Real.log_pow]; push_cast; ring,
      Real.exp_log (by positivity)]
    norm_num
    ring
  have hge : 16 * T * (1 / ε) ≤ (2 : ℝ) ^ (dpp T ε) := by
    rw [h2d, ← hexp]
    exact Real.exp_le_exp.mpr hkey
  rw [_root_.one_div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have : 16 * T * (1 / ε) * ε = 16 * T := by field_simp
  nlinarith

end MatrixPart

end Claim1212Proof

open Claim1212Proof

open scoped Matrix.Norms.L2Operator in
/-- **Claim 12.12** (arXiv:2511.09551v2, p. 66). -/
theorem solution (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (T : ℕ) (hT : 1 ≤ T) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε < 1) (M : ℝ) (hM : 0 < M) (W : Fin T → Matrix (Fock n ℓ) (Fock n ℓ) ℂ)
    (hpsd : ∀ i, (W i).PosSemidef) (hcomm : ∀ i j, Commute (W i) (W j))
    (hW : ∀ i, Pred127 M (W i)) (x : Fin T → Bool) :
    opNorm (oprod (fun i => eOp (x i) (W i)) -
      oprod (fun i => polyOp (pPoly (dpp T ε) (x i)) (expHalf (W i)))) ≤ ε / 2 := by
  set d := dpp T ε with hd
  set δ : ℝ := Real.sqrt 2 * (1 / 2) ^ d with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hfac := fun i => factor_bounds (x i) d (W i) (hpsd i)
  have hB : ∀ i, ‖polyOp (pPoly d (x i)) (expHalf (W i))‖ ≤ 1 + δ := by
    intro i
    have h1 := (hfac i).1
    have h2 := (hfac i).2
    have : polyOp (pPoly d (x i)) (expHalf (W i)) =
        eOp (x i) (W i) - (eOp (x i) (W i) - polyOp (pPoly d (x i)) (expHalf (W i))) := by abel
    rw [this]
    exact le_trans (norm_sub_le _ _) (add_le_add h1 h2)
  have htel := oprod_sub_le (fun i => eOp (x i) (W i))
    (fun i => polyOp (pPoly d (x i)) (expHalf (W i))) (1 + δ) δ (by linarith) hδ0
    (fun i => (hfac i).1) hB (fun i => (hfac i).2)
  show ‖_‖ ≤ ε / 2
  refine le_trans htel ?_
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  have hhalf := half_pow_dpp_le T hT ε hε hε1
  have hsqrt2 : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hδle : δ ≤ Real.sqrt 2 * (ε / (16 * T)) :=
    mul_le_mul_of_nonneg_left hhalf (Real.sqrt_nonneg 2)
  have hTδ : T * δ ≤ Real.sqrt 2 * ε / 16 := by
    have := mul_le_mul_of_nonneg_left hδle hTpos.le
    have e : (T : ℝ) * (Real.sqrt 2 * (ε / (16 * T))) = Real.sqrt 2 * ε / 16 := by
      field_simp
    linarith
  have hTδ1 : T * δ ≤ 1 := by nlinarith [Real.sqrt_nonneg 2]
  have hpow : (1 + δ) ^ T ≤ 3 := by
    have h1 : (1 + δ) ^ T ≤ Real.exp δ ^ T := by
      apply pow_le_pow_left₀ (by linarith)
      linarith [Real.add_one_le_exp δ]
    have h2 : Real.exp δ ^ T = Real.exp (T * δ) := by rw [← Real.exp_nat_mul]
    have h3 : Real.exp (T * δ) ≤ Real.exp 1 := Real.exp_le_exp.mpr hTδ1
    have h4 := Real.exp_one_lt_d9
    linarith
  calc (T : ℝ) * (1 + δ) ^ T * δ = (1 + δ) ^ T * (T * δ) := by ring
    _ ≤ 3 * (Real.sqrt 2 * ε / 16) :=
        mul_le_mul hpow hTδ (by positivity) (by norm_num)
    _ ≤ ε / 2 := by nlinarith
