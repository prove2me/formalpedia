-- Prove2me | solution 1 for WorldLine.proper_time_lorentz_invariant
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:05:17.13231+00:00
-- url     : https://prove2.me/submissions/7f0e0496-e346-4805-aa94-8b2247fa9067

import Definitions.hex_04.hex_fd.Def_WorldLine

set_option autoImplicit false

open WorldLine Matrix

set_option maxRecDepth 2048

private lemma mink_eq_dot (u v : Sp) : mink u v = dotProduct u (etaM.mulVec v) := by
  simp only [mink, etaM, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_succ, minkDiag]
  simp only [Fin.ext_iff, Fin.val_succ, Fin.isValue]
  norm_num
  rw [show (Fin.succ (2 : Fin 3) : Fin 4) = 3 by decide]
  ring

private lemma lorentz_preserves_mink (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : IsLorentz A)
    (u v : Sp) : mink (A.mulVec u) (A.mulVec v) = mink u v := by
  have ha : Aᵀ * etaM * A = etaM := hA
  calc
    mink (A.mulVec u) (A.mulVec v) = dotProduct (A.mulVec u) (etaM.mulVec (A.mulVec v)) :=
      mink_eq_dot _ _
    _ = dotProduct u ((Aᵀ * etaM * A).mulVec v) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
      exact dotProduct_comm _ _
    _ = mink u v := by rw [ha]; exact (mink_eq_dot u v).symm

theorem solution (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : IsLorentz A)
    (γ : ℝ → Sp) (hγ : ContDiff ℝ 1 γ) (t₁ t₂ : ℝ) :
    properTime (fun t => A.mulVec (γ t)) t₁ t₂ = properTime γ t₁ t₂ := by
  have hdiff : Differentiable ℝ γ := hγ.differentiable (by norm_num)
  have hderiv : ∀ t : ℝ, deriv (fun s => A.mulVec (γ s)) t = A.mulVec (deriv γ t) := by
    intro t
    apply HasDerivAt.deriv
    apply hasDerivAt_pi.2
    intro i
    change HasDerivAt (fun s => ∑ j, A i j * γ s j) (∑ j, A i j * deriv γ t j) t
    exact HasDerivAt.fun_sum (fun j _ =>
      ((hasDerivAt_pi.1 (hdiff t).hasDerivAt) j).const_mul (A i j))
  unfold properTime
  simp_rw [hderiv, lorentz_preserves_mink A hA]

