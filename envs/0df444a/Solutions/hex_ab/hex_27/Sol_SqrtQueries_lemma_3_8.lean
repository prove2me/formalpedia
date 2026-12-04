-- Prove2me | solution 1 for SqrtQueries.lemma_3_8
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:39:01.280058+00:00
-- url     : https://prove2.me/submissions/0752bec0-b63a-48af-96ac-05fc1b33e093

import Mathlib

open scoped Matrix.Norms.L2Operator

theorem solution {n : Type*} [Fintype n] [DecidableEq n] (A R : Matrix n n ℂ) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ => NormedSpace.exp (((s : ℂ) * Complex.I) • A) * R *
        NormedSpace.exp ((-((s : ℂ) * Complex.I)) • A)) t =
      (fun Z => (Complex.I • A) * Z - Z * (Complex.I • A))^[k]
        (NormedSpace.exp (((t : ℂ) * Complex.I) • A) * R *
          NormedSpace.exp ((-((t : ℂ) * Complex.I)) • A)) := by
  set X : Matrix n n ℂ := Complex.I • A with hX
  set f : ℝ → Matrix n n ℂ := fun s => NormedSpace.exp (((s : ℂ) * Complex.I) • A) * R *
        NormedSpace.exp ((-((s : ℂ) * Complex.I)) • A) with hf
  set L : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
    ContinuousLinearMap.mul ℂ (Matrix n n ℂ) X -
      (ContinuousLinearMap.mul ℂ (Matrix n n ℂ)).flip X with hL
  have hLapp : ∀ Z, L Z = X * Z - Z * X := fun Z => by simp [hL]
  have hfeq : f = fun s : ℝ => NormedSpace.exp (s • X) * R * NormedSpace.exp (s • (-X)) := by
    funext s
    simp only [hf, hX, ← Complex.coe_smul, smul_smul, smul_neg, neg_smul]
  have hd : ∀ s : ℝ, HasDerivAt f (L (f s)) s := by
    intro s
    rw [hfeq]
    have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) X s
    have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-X) s
    refine ((h1.mul_const R).mul h2).congr_deriv ?_
    rw [hLapp]
    noncomm_ring
  have hiter : ∀ j : ℕ, ∀ s : ℝ, HasDerivAt (fun s => (⇑L)^[j] (f s)) ((⇑L)^[j] (L (f s))) s := by
    intro j
    induction j with
    | zero => simpa using hd
    | succ j ih =>
      intro s
      simp only [Function.iterate_succ_apply']
      exact (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (ih s)
  have hk : ∀ j : ℕ, iteratedDeriv j f = fun s => (⇑L)^[j] (f s) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iteratedDeriv_succ, ih]
      funext s
      rw [(hiter j s).deriv, ← Function.iterate_succ_apply]
  have hLfun : (fun Z => X * Z - Z * X) = ⇑L := funext fun Z => (hLapp Z).symm
  show iteratedDeriv k f t = (fun Z => X * Z - Z * X)^[k] (f t)
  rw [hk, hLfun]
