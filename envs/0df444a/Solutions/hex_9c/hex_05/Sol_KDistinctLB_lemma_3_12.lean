-- Prove2me | solution 1 for KDistinctLB.lemma_3_12
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:06:21.141501+00:00
-- url     : https://prove2.me/submissions/da6ff3f2-c94f-4890-8289-ecdb6cd05cf9

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Theorems.hex_67.hex_8f.Thm_KDistinctLB_claim_3_7
import Theorems.hex_b4.hex_e4.Thm_KDistinctLB_proposition_3_11

open Classical

open KDistinctLB

open scoped Kronecker

namespace KD36

variable {n q : ℕ} [NeZero q] {M I R W : Type*} [Fintype M] [Fintype I] [Fintype R]
  [Fintype W] [DecidableEq W]

lemma app_apply {ι κ : Type*} [Fintype ι] (K : Matrix κ ι ℂ) (v : EuclideanSpace ℂ ι) (k : κ) :
    app K v k = ∑ i, K k i * v i := by
  simp [app, Matrix.mulVec, dotProduct]

lemma app_liftA {ι κ α : Type*} [Fintype ι] [Fintype α] [DecidableEq α] (K : Matrix κ ι ℂ)
    (v : EuclideanSpace ℂ (ι × α)) (j : κ) (a : α) :
    app (liftA K) v (j, a) = ∑ x, K j x * v (x, a) := by
  rw [app_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp [liftA, Matrix.kroneckerMap_apply, Matrix.one_apply]

lemma app_onA {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] (U : Matrix α α ℂ)
    (v : EuclideanSpace ℂ (ι × α)) (x : ι) (a : α) :
    app (onA U) v (x, a) = ∑ a', U a a' * v (x, a') := by
  rw [app_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · refine Finset.sum_congr rfl (fun a' _ => ?_)
    simp [onA, Matrix.kroneckerMap_apply, Matrix.one_apply]
  · intro x' _ hx'
    refine Finset.sum_eq_zero (fun a' _ => ?_)
    simp [onA, Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hx']
  · simp

lemma app_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) (v : EuclideanSpace ℂ ι)
    (p : ι) : app (Matrix.diagonal d) v p = d p * v p := by
  rw [app_apply]
  rw [Finset.sum_eq_single p]
  · simp
  · intro b _ hb
    simp [Matrix.diagonal_apply_ne _ (Ne.symm hb)]
  · simp

lemma oracle_eq (x : Inp n q) :
    (oracle x : Matrix (Reg n q W) (Reg n q W) ℂ) =
      Matrix.diagonal (fun p : Reg n q W => zeta q (p.1.2 * x p.1.1)) := by
  unfold oracle SelectiveDPT.phaseOracle
  rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
  congr 1
  funext p
  simp [zeta]

lemma st_succ_apply (A : QueryAlg n q W R) (x : Inp n q) (t : ℕ) (a : Reg n q W) :
    A.st x (t + 1) a = zeta q (a.1.2 * x a.1.1) *
      ∑ a', (A.U t : Matrix (Reg n q W) (Reg n q W) ℂ) a a' * A.st x t a' := by
  show app (oracle x) (app (A.U t : Matrix (Reg n q W) (Reg n q W) ℂ) (A.st x t)) a = _
  rw [oracle_eq, app_diag, app_apply]

lemma psi_apply (A : QueryAlg n q W R) :
    ∀ t (x : Inp n q) (a : Reg n q W),
      A.psi t (x, a) = ((Real.sqrt ((q : ℝ) ^ n))⁻¹ : ℂ) * A.st x t a := by
  intro t
  induction t with
  | zero =>
    intro x a
    simp [QueryAlg.psi, QueryAlg.unifInit, QueryAlg.st]
  | succ t ih =>
    intro x a
    show app combOracleX (app (onA (A.U t : Matrix (Reg n q W) (Reg n q W) ℂ)) (A.psi t)) (x, a) = _
    rw [combOracleX, app_diag, app_onA, st_succ_apply]
    simp only [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a' _ => ?_)
    ring

lemma psi'_apply (A : QueryAlg n q W R) (t : ℕ) (x : Inp n q) (a : Reg n q W) :
    A.psi' t (x, a) = ((Real.sqrt ((q : ℝ) ^ n))⁻¹ : ℂ) * A.st' x t a := by
  show app (onA (A.U t : Matrix (Reg n q W) (Reg n q W) ℂ)) (A.psi t) (x, a) = _
  rw [app_onA, QueryAlg.st', app_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a' _ => ?_)
  rw [psi_apply]
  ring

end KD36

namespace KD36

variable {n q : ℕ} [NeZero q] {M I R W : Type*} [Fintype M] [Fintype I] [Fintype R]
  [Fintype W] [DecidableEq W]

lemma runY_apply (P : HiddenProblem n q M I R) (A : QueryAlg n q W R) (w : I → ℂ) :
    ∀ t (j : I) (a : Reg n q W),
      P.runY A (WithLp.toLp 2 fun p : I × Reg n q W => w p.1 * A.init p.2) t (j, a) =
        w j * A.st (P.str j) t a := by
  intro t
  induction t with
  | zero =>
    intro j a
    simp [HiddenProblem.runY, QueryAlg.st]
  | succ t ih =>
    intro j a
    show app (P.combOracleY (W := W)) (app (onA (A.U t : Matrix (Reg n q W) (Reg n q W) ℂ))
      (P.runY A _ t)) (j, a) = _
    rw [HiddenProblem.combOracleY, app_diag, app_onA, st_succ_apply]
    simp only [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a' _ => ?_)
    ring

lemma runY'_apply (P : HiddenProblem n q M I R) (A : QueryAlg n q W R) (w : I → ℂ) (t : ℕ)
    (j : I) (a : Reg n q W) :
    P.runY' A (WithLp.toLp 2 fun p : I × Reg n q W => w p.1 * A.init p.2) t (j, a) =
      w j * A.st' (P.str j) t a := by
  show app (onA (A.U t : Matrix (Reg n q W) (Reg n q W) ℂ)) (P.runY A _ t) (j, a) = _
  rw [app_onA, QueryAlg.st', app_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a' _ => ?_)
  rw [runY_apply]
  ring

lemma sqrt_qn_ne : ((Real.sqrt ((q : ℝ) ^ n) : ℝ) : ℂ) ≠ 0 := by
  have hq : (0 : ℝ) < (q : ℝ) := by
    have := NeZero.ne q
    exact_mod_cast Nat.pos_of_ne_zero this
  have : 0 < Real.sqrt ((q : ℝ) ^ n) := Real.sqrt_pos.mpr (pow_pos hq n)
  exact_mod_cast this.ne'

lemma qn_nonneg : (0 : ℝ) ≤ (q : ℝ) ^ n := pow_nonneg (Nat.cast_nonneg _) n

/-- `Υ` applied to a uniform superposition. -/
lemma liftUps_apply (P : HiddenProblem n q M I R) (v : EuclideanSpace ℂ (Inp n q × Reg n q W))
    (f : Inp n q → Reg n q W → ℂ)
    (hv : ∀ x a, v (x, a) = ((Real.sqrt ((q : ℝ) ^ n))⁻¹ : ℂ) * f x a) (j : I) (a : Reg n q W) :
    app (liftA P.Ups) v (j, a) = ((Real.sqrt (P.prob j) : ℝ) : ℂ) * f (P.str j) a := by
  rw [app_liftA]
  simp only [HiddenProblem.Ups, hv, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  rw [Real.sqrt_mul qn_nonneg, Complex.ofReal_mul]
  have h := (sqrt_qn_ne (q := q) (n := n))
  field_simp

lemma liftUpsT_apply (P : HiddenProblem n q M I R) (μ : M)
    (v : EuclideanSpace ℂ (Inp n q × Reg n q W)) (f : Inp n q → Reg n q W → ℂ)
    (hv : ∀ x a, v (x, a) = ((Real.sqrt ((q : ℝ) ^ n))⁻¹ : ℂ) * f x a) (j : I) (a : Reg n q W) :
    app (liftA (P.UpsT μ)) v (j, a) =
      (if P.typ j = μ then ((Real.sqrt (P.prob j / P.typeProb μ) : ℝ) : ℂ) else 0) *
        f (P.str j) a := by
  rw [app_liftA]
  by_cases hj : P.typ j = μ
  · simp only [HiddenProblem.UpsT, hj, true_and, hv, ite_mul, zero_mul, if_true]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    rw [mul_div_assoc, Real.sqrt_mul qn_nonneg, Complex.ofReal_mul]
    have h := (sqrt_qn_ne (q := q) (n := n))
    field_simp
  · simp [HiddenProblem.UpsT, hj]

lemma initYT_eq (P : HiddenProblem n q M I R) (A : QueryAlg n q W R) (μ : M) :
    P.initYT A μ = WithLp.toLp 2 fun p : I × Reg n q W =>
      (if P.typ p.1 = μ then ((Real.sqrt (P.prob p.1 / P.typeProb μ) : ℝ) : ℂ) else 0) *
        A.init p.2 := by
  ext p
  simp only [HiddenProblem.initYT, PiLp.toLp_apply]
  split_ifs <;> simp

end KD36


namespace KD36

variable {n q : ℕ} [NeZero q] {M I R W : Type*} [Fintype M] [Fintype I] [Fintype R]
  [Fintype W] [DecidableEq W]

lemma norm_sq_eq {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) :
    ‖v‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]

lemma eq_of_sq_eq' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a = b := by
  have := (sq_eq_sq_iff_abs_eq_abs a b).mp h
  rwa [abs_of_nonneg ha, abs_of_nonneg hb] at this

lemma norm_app_unitary {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) (v : EuclideanSpace ℂ α) :
    ‖app (U : Matrix α α ℂ) v‖ = ‖v‖ := by
  have h1 : ‖app (U : Matrix α α ℂ) v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ]
    congr 1
    simp only [app, EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp]
    have hU : Matrix.conjTranspose (U : Matrix α α ℂ) * (U : Matrix α α ℂ) = 1 := by
      have := Matrix.UnitaryGroup.star_mul_self U
      simpa [Matrix.star_eq_conjTranspose] using this
    rw [Matrix.star_mulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
    exact dotProduct_comm _ _
  exact eq_of_sq_eq' (norm_nonneg _) (norm_nonneg _) h1

lemma norm_zeta (a : ZMod q) : ‖zeta q a‖ = 1 := by
  unfold zeta SelectiveDPT.rootPow
  have : 2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℕ) : ℂ) / (q : ℂ) =
      ((2 * Real.pi * (a.val : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma norm_app_oracle (x : Inp n q) (v : EuclideanSpace ℂ (Reg n q W)) :
    ‖app (oracle x : Matrix (Reg n q W) (Reg n q W) ℂ) v‖ = ‖v‖ := by
  have h : ‖app (oracle x : Matrix (Reg n q W) (Reg n q W) ℂ) v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq, oracle_eq]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [app_diag, norm_mul, norm_zeta, one_mul]
  exact eq_of_sq_eq' (norm_nonneg _) (norm_nonneg _) h

lemma norm_st (A : QueryAlg n q W R) (x : Inp n q) : ∀ t, ‖A.st x t‖ = 1 := by
  intro t
  induction t with
  | zero => exact A.init_norm
  | succ t ih =>
    show ‖app (oracle x) (app (A.U t : Matrix (Reg n q W) (Reg n q W) ℂ) (A.st x t))‖ = 1
    rw [norm_app_oracle, norm_app_unitary, ih]

lemma norm_st' (A : QueryAlg n q W R) (x : Inp n q) (t : ℕ) : ‖A.st' x t‖ = 1 := by
  rw [QueryAlg.st', norm_app_unitary, norm_st]

lemma sum_st_sq (A : QueryAlg n q W R) (x : Inp n q) (t : ℕ) :
    ∑ a, ‖A.st x t a‖ ^ 2 = 1 := by
  rw [← norm_sq_eq, norm_st, one_pow]

lemma sum_st'_sq (A : QueryAlg n q W R) (x : Inp n q) (t : ℕ) :
    ∑ a, ‖A.st' x t a‖ ^ 2 = 1 := by
  rw [← norm_sq_eq, norm_st', one_pow]

/-- A vector with coordinates `c_j f_j(a)`, `‖f_j‖ = 1`, has squared norm `Σ_j |c_j|²`. -/
lemma norm_weighted (v : EuclideanSpace ℂ (I × Reg n q W)) (c : I → ℂ)
    (f : I → EuclideanSpace ℂ (Reg n q W)) (hf : ∀ j, ∑ a, ‖f j a‖ ^ 2 = 1)
    (hv : ∀ j a, v (j, a) = c j * f j a) : ‖v‖ ^ 2 = ∑ j, ‖c j‖ ^ 2 := by
  rw [norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [hv, norm_mul, mul_pow]
  rw [← Finset.mul_sum, hf, mul_one]

lemma norm_sqrt_sq (p : ℝ) (hp : 0 ≤ p) : ‖((Real.sqrt p : ℝ) : ℂ)‖ ^ 2 = p := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hp]

lemma sum_weights (P : HiddenProblem n q M I R) (hP : P.IsDistribution) :
    ∑ j, ‖((Real.sqrt (P.prob j) : ℝ) : ℂ)‖ ^ 2 = 1 := by
  rw [← hP.2]
  exact Finset.sum_congr rfl (fun j _ => norm_sqrt_sq _ (hP.1 j))

lemma sum_weightsT (P : HiddenProblem n q M I R) (hP : P.IsDistribution) (hpos : P.TypesPos)
    (μ : M) :
    ∑ j, ‖(if P.typ j = μ then ((Real.sqrt (P.prob j / P.typeProb μ) : ℝ) : ℂ) else 0)‖ ^ 2
      = 1 := by
  have hμ := hpos μ
  have h : ∀ j, ‖(if P.typ j = μ then ((Real.sqrt (P.prob j / P.typeProb μ) : ℝ) : ℂ) else 0)‖ ^ 2
      = (if P.typ j = μ then P.prob j else 0) / P.typeProb μ := by
    intro j
    split_ifs
    · exact norm_sqrt_sq _ (div_nonneg (hP.1 j) hμ.le)
    · simp
  simp only [h]
  rw [← Finset.sum_div]
  exact div_self hμ.ne'

end KD36


namespace KD36

variable {n q : ℕ} [NeZero q] {M I R W : Type*} [Fintype M] [Fintype I] [Fintype R]
  [Fintype W] [DecidableEq W]

lemma app_add' {ι κ : Type*} [Fintype ι] (K : Matrix κ ι ℂ) (x y : EuclideanSpace ℂ ι) :
    app K (x + y) = app K x + app K y := by
  ext k
  simp [app, Matrix.mulVec_add]

/-- An orthogonal projector does not increase norms. -/
lemma norm_app_proj_le {α : Type*} [Fintype α] (Pr : Matrix α α ℂ) (hH : Pr.IsHermitian)
    (hI : Pr * Pr = Pr) (x : EuclideanSpace ℂ α) : ‖app Pr x‖ ≤ ‖x‖ := by
  have hinner : inner ℂ (app Pr x) (app Pr x) = inner ℂ x (app Pr x) := by
    simp only [app, EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp]
    rw [Matrix.star_mulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      hH.eq, hI, dotProduct_comm]
  have h1 : ‖app Pr x‖ ^ 2 ≤ ‖x‖ * ‖app Pr x‖ := by
    rw [@norm_sq_eq_re_inner ℂ, hinner]
    exact re_inner_le_norm x (app Pr x)
  rcases eq_or_lt_of_le (norm_nonneg (app Pr x)) with h0 | hpos
  · rw [← h0]
    exact norm_nonneg _
  · nlinarith

lemma norm_UpsPsi' (P : HiddenProblem n q M I R) (hP : P.IsDistribution)
    (A : QueryAlg n q W R) (T : ℕ) : ‖app (liftA P.Ups) (A.psi' T)‖ = 1 := by
  have h : ‖app (liftA P.Ups) (A.psi' T)‖ ^ 2 = 1 := by
    rw [norm_weighted _ (fun j => ((Real.sqrt (P.prob j) : ℝ) : ℂ)) (fun j => A.st' (P.str j) T)
      (fun j => sum_st'_sq A _ T) (fun j a => liftUps_apply P _ _ (psi'_apply A T) j a)]
    exact sum_weights P hP
  exact eq_of_sq_eq' (norm_nonneg _) zero_le_one (by rw [h, one_pow])

end KD36

open KD36 in
theorem solution {n q : ℕ} [NeZero q] {M I R W : Type*} [Fintype M] [Fintype I]
    [Fintype R] [Fintype W] [DecidableEq W] (P : HiddenProblem n q M I R)
    (hP : P.IsDistribution) (A : QueryAlg n q W R) (T : ℕ) (γ δ : ℝ) (hγ : 0 ≤ γ)
    (u v : EuclideanSpace ℂ (I × Reg n q W)) (huv : app (liftA P.Ups) (A.psi' T) = u + v)
    (hu : ‖u‖ ≤ δ) (hv : P.IsStronglyAC γ v) :
    P.successProb A T ≤ (γ + δ) ^ 2 := by
  obtain ⟨H, hH, hvH⟩ := hv
  -- the subspace `H ⊗ A`
  let K : Submodule ℂ (EuclideanSpace ℂ (I × Reg n q W)) :=
    { carrier := {φ | InTensor H φ}
      add_mem' := by
        intro a b ha hb x
        have : (WithLp.toLp 2 fun i => (a + b) (i, x) : EuclideanSpace ℂ I) =
            (WithLp.toLp 2 fun i => a (i, x)) + (WithLp.toLp 2 fun i => b (i, x)) := by
          ext i
          simp
        rw [this]
        exact H.add_mem (ha x) (hb x)
      zero_mem' := by
        intro x
        have : (WithLp.toLp 2 fun i => (0 : EuclideanSpace ℂ (I × Reg n q W)) (i, x) :
            EuclideanSpace ℂ I) = 0 := by
          ext i
          simp
        rw [this]
        exact H.zero_mem
      smul_mem' := by
        intro c a ha x
        have : (WithLp.toLp 2 fun i => (c • a) (i, x) : EuclideanSpace ℂ I) =
            c • (WithLp.toLp 2 fun i => a (i, x)) := by
          ext i
          simp
        rw [this]
        exact H.smul_mem c (ha x) }
  set ψ := app (liftA P.Ups) (A.psi' T) with hψ
  set w := K.starProjection ψ with hw
  have hwK : w ∈ K := K.starProjection_apply_mem ψ
  have hvK : v ∈ K := hvH
  -- `w` is at least as close to `ψ` as `v`
  have hdist : ‖ψ - w‖ ≤ δ := by
    have h1 : ‖ψ - w‖ ≤ ‖ψ - v‖ := by
      rw [hw, Submodule.starProjection_minimal]
      exact ciInf_le ⟨0, fun _ ⟨x, hx⟩ => hx ▸ norm_nonneg _⟩ (⟨v, hvK⟩ : K)
    have h2 : ψ - v = u := by rw [huv]; abel
    rw [h2] at h1
    linarith
  have hwn : ‖w‖ ≤ 1 := by
    have := K.norm_starProjection_apply_le ψ
    rw [← hw, hψ, norm_UpsPsi' P hP A T] at this
    exact this
  -- the projector `Π`
  obtain ⟨hsucc, hHerm, hIdem⟩ := KDistinctLB.claim_3_7 P hP.1 A T
  have hw_ac : ‖app (P.PiOp A.meas) w‖ ≤ γ * ‖w‖ :=
    KDistinctLB.proposition_3_11 P γ hγ w ⟨H, hH, hwK⟩ A.meas A.meas_orth
  have hrest : ‖app (P.PiOp A.meas) (ψ - w)‖ ≤ ‖ψ - w‖ :=
    norm_app_proj_le _ hHerm hIdem _
  have hsplit : app (P.PiOp A.meas) ψ = app (P.PiOp A.meas) w + app (P.PiOp A.meas) (ψ - w) := by
    rw [← app_add']
    congr 1
    abel
  have hbound : ‖app (P.PiOp A.meas) ψ‖ ≤ γ + δ := by
    rw [hsplit]
    calc ‖app (P.PiOp A.meas) w + app (P.PiOp A.meas) (ψ - w)‖
        ≤ ‖app (P.PiOp A.meas) w‖ + ‖app (P.PiOp A.meas) (ψ - w)‖ := norm_add_le _ _
      _ ≤ γ * ‖w‖ + ‖ψ - w‖ := add_le_add hw_ac hrest
      _ ≤ γ * 1 + δ := by
          have : γ * ‖w‖ ≤ γ * 1 := mul_le_mul_of_nonneg_left hwn hγ
          linarith
      _ = γ + δ := by ring
  rw [hsucc]
  exact pow_le_pow_left₀ (norm_nonneg _) hbound 2
