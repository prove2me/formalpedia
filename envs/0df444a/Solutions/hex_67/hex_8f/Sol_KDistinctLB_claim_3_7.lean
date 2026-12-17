-- Prove2me | solution 1 for KDistinctLB.claim_3_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:50:34.044474+00:00
-- url     : https://prove2.me/submissions/63c9ec5c-2722-4a4b-b4a2-b8be467f4950

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem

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

lemma norm_sq_eq' {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) :
    ‖v‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]

lemma inner_app_eq_zero {α : Type*} [Fintype α] (A B : Matrix α α ℂ) (hA : A.IsHermitian)
    (hAB : A * B = 0) (φ : EuclideanSpace ℂ α) :
    inner ℂ (app A φ) (app B φ) = 0 := by
  simp only [app, EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp]
  rw [Matrix.star_mulVec, dotProduct_comm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    hA.eq, hAB, Matrix.zero_mulVec, dotProduct_zero]

lemma norm_sum_proj_sq {α : Type*} [Fintype α] [DecidableEq α] (Pm : R → Matrix α α ℂ)
    (hPm : IsOrthMeas Pm) (S : Finset R) (φ : EuclideanSpace ℂ α) :
    ‖∑ ρ ∈ S, app (Pm ρ) φ‖ ^ 2 = ∑ ρ ∈ S, ‖app (Pm ρ) φ‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, sum_inner]
  simp only [inner_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun ρ hρ => ?_)
  rw [map_sum, Finset.sum_eq_single ρ]
  · rw [@norm_sq_eq_re_inner ℂ]
  · intro ρ' _ hne
    rw [inner_app_eq_zero _ _ (hPm.1 ρ) (hPm.2.2.1 ρ ρ' (Ne.symm hne)) φ, map_zero]
  · intro h
    exact absurd hρ h

lemma norm_weighted' (v : EuclideanSpace ℂ (I × Reg n q W)) (c : I → ℂ)
    (f : I → EuclideanSpace ℂ (Reg n q W))
    (hv : ∀ j a, v (j, a) = c j * f j a) : ‖v‖ ^ 2 = ∑ j, ‖c j‖ ^ 2 * ‖f j‖ ^ 2 := by
  rw [norm_sq_eq', Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [hv, norm_mul, mul_pow]
  rw [← Finset.mul_sum, norm_sq_eq']

lemma PiOp_entry (P : HiddenProblem n q M I R) (Pm : R → Matrix (Reg n q W) (Reg n q W) ℂ)
    (j j' : I) (a a' : Reg n q W) :
    P.PiOp Pm (j, a) (j', a') =
      if j = j' then ∑ ρ, (if P.correct (P.typ j) ρ then Pm ρ a a' else 0) else 0 := by
  unfold HiddenProblem.PiOp
  rw [Matrix.sum_apply]
  by_cases hjj : j = j'
  · subst hjj
    simp only [if_true]
    refine Finset.sum_congr rfl (fun ρ _ => ?_)
    simp only [Matrix.kroneckerMap_apply, HiddenProblem.Mrho, Matrix.diagonal_apply_eq]
    split_ifs <;> simp
  · simp only [hjj, if_false]
    refine Finset.sum_eq_zero (fun ρ _ => ?_)
    simp [Matrix.kroneckerMap_apply, HiddenProblem.Mrho, Matrix.diagonal_apply_ne _ hjj]

lemma PiOp_app (P : HiddenProblem n q M I R) (Pm : R → Matrix (Reg n q W) (Reg n q W) ℂ)
    (v : EuclideanSpace ℂ (I × Reg n q W)) (j : I) (a : Reg n q W) :
    app (P.PiOp Pm) v (j, a) =
      ∑ ρ ∈ Finset.univ.filter (fun ρ => P.correct (P.typ j) ρ),
        ∑ a', Pm ρ a a' * v (j, a') := by
  rw [app_apply, Fintype.sum_prod_type]
  simp only [PiOp_entry, ite_mul, zero_mul]
  rw [Finset.sum_eq_single j]
  · simp only [if_true, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun ρ _ => ?_)
    split_ifs <;> simp
  · intro j' _ hj'
    simp [Ne.symm hj']
  · intro h
    exact absurd (Finset.mem_univ j) h

end KD36

open KD36 in
theorem solution {n q : ℕ} [NeZero q] {M I R W : Type*} [Fintype M] [Fintype I]
    [Fintype R] [Fintype W] [DecidableEq W] (P : HiddenProblem n q M I R)
    (hP : ∀ j, 0 ≤ P.prob j) (A : QueryAlg n q W R) (T : ℕ) :
    P.successProb A T = ‖app (P.PiOp A.meas) (app (liftA P.Ups) (A.psi' T))‖ ^ 2 ∧
      (P.PiOp A.meas).IsHermitian ∧ P.PiOp A.meas * P.PiOp A.meas = P.PiOp A.meas := by
  obtain ⟨hHerm, hIdem, hOrth, _⟩ := A.meas_orth
  have hMherm : ∀ ρ, (P.Mrho ρ).IsHermitian := by
    intro ρ
    unfold HiddenProblem.Mrho
    apply Matrix.isHermitian_diagonal_of_self_adjoint
    ext j
    simp only [Pi.star_apply]
    split_ifs <;> simp
  refine ⟨?_, ?_, ?_⟩
  · -- the success probability
    set v := app (liftA P.Ups) (A.psi' T) with hv
    have hv' : ∀ j a, v (j, a) = ((Real.sqrt (P.prob j) : ℝ) : ℂ) * A.st' (P.str j) T a :=
      fun j a => liftUps_apply P _ _ (psi'_apply A T) j a
    have hw : ∀ j a, app (P.PiOp A.meas) v (j, a) = ((Real.sqrt (P.prob j) : ℝ) : ℂ) *
        (∑ ρ ∈ Finset.univ.filter (fun ρ => P.correct (P.typ j) ρ),
          app (A.meas ρ) (A.st' (P.str j) T)) a := by
      intro j a
      rw [PiOp_app]
      simp only [hv', WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun ρ _ => ?_)
      rw [app_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a' _ => ?_)
      ring
    rw [norm_weighted' _ _ _ hw, HiddenProblem.successProb]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [norm_sum_proj_sq A.meas A.meas_orth, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hP j), Finset.sum_filter]
  · -- Hermitian
    unfold Matrix.IsHermitian HiddenProblem.PiOp
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl (fun ρ _ => ?_)
    rw [Matrix.conjTranspose_kronecker, (hMherm ρ).eq, (hHerm ρ).eq]
  · -- idempotent
    unfold HiddenProblem.PiOp
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun ρ _ => ?_)
    rw [Finset.sum_eq_single ρ]
    · rw [← Matrix.mul_kronecker_mul, hIdem ρ]
      congr 1
      unfold HiddenProblem.Mrho
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext j
      split_ifs <;> simp
    · intro ρ' _ hne
      rw [← Matrix.mul_kronecker_mul, hOrth ρ ρ' (Ne.symm hne), Matrix.kronecker_zero]
    · intro h
      exact absurd (Finset.mem_univ ρ) h
