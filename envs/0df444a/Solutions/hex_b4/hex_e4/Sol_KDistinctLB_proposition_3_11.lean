-- Prove2me | solution 1 for KDistinctLB.proposition_3_11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:58:04.52108+00:00
-- url     : https://prove2.me/submissions/4dbe5d63-3d71-4fc8-9c96-20a2184f4bd6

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

namespace KD36

variable {n q : ℕ} [NeZero q] {M I R W : Type*} [Fintype M] [Fintype I] [Fintype R]
  [Fintype W] [DecidableEq W]

lemma sum_proj_sq {α : Type*} [Fintype α] [DecidableEq α] (Pm : R → Matrix α α ℂ)
    (hPm : IsOrthMeas Pm) (x : EuclideanSpace ℂ α) :
    ∑ ρ, ‖app (Pm ρ) x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [← norm_sum_proj_sq Pm hPm Finset.univ x]
  congr 2
  ext a
  simp only [WithLp.ofLp_sum, Finset.sum_apply, app_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← Matrix.sum_apply, hPm.2.2.2]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Matrix.one_apply_ne (Ne.symm hb)]
  · simp

end KD36

open KD36 in
theorem solution {n q : ℕ} [NeZero q] {M I R W : Type*} [Fintype M]
    [Fintype I] [Fintype R] [Fintype W] [DecidableEq W] (P : HiddenProblem n q M I R)
    (γ : ℝ) (hγ : 0 ≤ γ) (ψ : EuclideanSpace ℂ (I × Reg n q W)) (hψ : P.IsStronglyAC γ ψ)
    (Pm : R → Matrix (Reg n q W) (Reg n q W) ℂ) (hPm : IsOrthMeas Pm) :
    ‖app (P.PiOp Pm) ψ‖ ≤ γ * ‖ψ‖ := by
  obtain ⟨H, hH, hψH⟩ := hψ
  -- rows and columns of `ψ`
  let row : I → EuclideanSpace ℂ (Reg n q W) := fun j => WithLp.toLp 2 fun a => ψ (j, a)
  let col : R → Reg n q W → EuclideanSpace ℂ I := fun ρ a =>
    WithLp.toLp 2 fun j => app (Pm ρ) (row j) a
  have hcolH : ∀ ρ a, col ρ a ∈ H := by
    intro ρ a
    have : col ρ a = ∑ a', Pm ρ a a' • (WithLp.toLp 2 fun j => ψ (j, a') :
        EuclideanSpace ℂ I) := by
      ext j
      simp only [col, row, PiLp.toLp_apply, app_apply, WithLp.ofLp_sum, Finset.sum_apply,
        PiLp.smul_apply, smul_eq_mul]
    rw [this]
    exact Submodule.sum_mem _ (fun a' _ => Submodule.smul_mem _ _ (hψH a'))
  have hM : ∀ ρ (v : EuclideanSpace ℂ I),
      ‖app (P.Mrho ρ) v‖ ^ 2 = ∑ j, if P.correct (P.typ j) ρ then ‖v j‖ ^ 2 else 0 := by
    intro ρ v
    rw [norm_sq_eq']
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [HiddenProblem.Mrho, app_diag]
    split_ifs <;> simp
  -- the left-hand side
  have hrow : ∀ j a, app (P.PiOp Pm) ψ (j, a) =
      (∑ ρ ∈ Finset.univ.filter (fun ρ => P.correct (P.typ j) ρ), app (Pm ρ) (row j)) a := by
    intro j a
    rw [PiOp_app]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, app_apply]
    rfl
  have hL : ‖app (P.PiOp Pm) ψ‖ ^ 2 =
      ∑ ρ, ∑ a, ∑ j, if P.correct (P.typ j) ρ then ‖col ρ a j‖ ^ 2 else 0 := by
    rw [norm_sq_eq', Fintype.sum_prod_type]
    simp only [hrow]
    have h1 : ∀ j, ∑ a, ‖(∑ ρ ∈ Finset.univ.filter (fun ρ => P.correct (P.typ j) ρ),
        app (Pm ρ) (row j)) a‖ ^ 2 =
        ∑ ρ, if P.correct (P.typ j) ρ then ‖app (Pm ρ) (row j)‖ ^ 2 else 0 := by
      intro j
      rw [← norm_sq_eq', norm_sum_proj_sq Pm hPm, Finset.sum_filter]
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun ρ _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    split_ifs
    · rw [norm_sq_eq']
    · simp
  -- the bound
  have hcol : ∀ ρ a, (∑ j, if P.correct (P.typ j) ρ then ‖col ρ a j‖ ^ 2 else 0) ≤
      γ ^ 2 * ‖col ρ a‖ ^ 2 := by
    intro ρ a
    rw [← hM]
    have h := hH (col ρ a) (hcolH ρ a) ρ
    have h0 : 0 ≤ ‖app (P.Mrho ρ) (col ρ a)‖ := norm_nonneg _
    calc ‖app (P.Mrho ρ) (col ρ a)‖ ^ 2 ≤ (γ * ‖col ρ a‖) ^ 2 := pow_le_pow_left₀ h0 h 2
      _ = γ ^ 2 * ‖col ρ a‖ ^ 2 := by ring
  have hR : ∑ ρ, ∑ a, ‖col ρ a‖ ^ 2 = ‖ψ‖ ^ 2 := by
    have h1 : ∀ ρ a, ‖col ρ a‖ ^ 2 = ∑ j, ‖app (Pm ρ) (row j) a‖ ^ 2 := by
      intro ρ a
      rw [norm_sq_eq']
    simp only [h1]
    have h2 : ∀ ρ, ∑ a, ∑ j, ‖app (Pm ρ) (row j) a‖ ^ 2 = ∑ j, ‖app (Pm ρ) (row j)‖ ^ 2 := by
      intro ρ
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [norm_sq_eq']
    simp only [h2]
    rw [Finset.sum_comm]
    simp only [sum_proj_sq Pm hPm]
    rw [norm_sq_eq' ψ, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [norm_sq_eq']
  have hsq : ‖app (P.PiOp Pm) ψ‖ ^ 2 ≤ (γ * ‖ψ‖) ^ 2 := by
    rw [hL, mul_pow, ← hR, Finset.mul_sum]
    refine Finset.sum_le_sum (fun ρ _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun a _ => hcol ρ a)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hγ (norm_nonneg _))
    (by norm_num : (2 : ℕ) ≠ 0)).mp hsq
