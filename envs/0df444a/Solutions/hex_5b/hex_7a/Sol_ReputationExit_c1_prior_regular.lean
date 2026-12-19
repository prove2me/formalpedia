-- Prove2me | solution 1 for ReputationExit.c1_prior_regular
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:50:51.750488+00:00
-- url     : https://prove2.me/submissions/f992ae7c-3dc7-4b58-9bfc-60ddb31823f5

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Basic

set_option autoImplicit false

namespace ReputationExit

/-- **`C¹` priors with bounded derivative are regular**: if `p` is continuously differentiable with
`|p'| ≤ M` and `p(θ) > 0`, then `p` is `M`-Lipschitz and `log p` is strictly differentiable at
`θ` (with derivative `p'(θ)/p(θ)`). -/
theorem c1_prior_regular_main (p : ℝ → ℝ) (hp : ContDiff ℝ 1 p) {M : ℝ}
    (hM : ∀ x, |deriv p x| ≤ M) {θ : ℝ} (hθ : 0 < p θ) :
    (∀ s t, |p s - p t| ≤ M * |s - t|) ∧
    HasStrictDerivAt (fun x => Real.log (p x)) (deriv p θ / p θ) θ := by
  have hd : Differentiable ℝ p := hp.differentiable one_ne_zero
  constructor
  · intro s t
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := p) (f' := deriv p) (s := Set.univ) (x := t) (y := s)
      (fun x _ => (hd x).hasDerivAt.hasDerivWithinAt)
      (fun x _ => by rw [Real.norm_eq_abs]; exact hM x) convex_univ trivial trivial
    simpa [Real.norm_eq_abs] using this
  · exact (hp.contDiffAt.hasStrictDerivAt one_ne_zero).log hθ.ne'

end ReputationExit

theorem solution (p : ℝ → ℝ) (hp : ContDiff ℝ 1 p) {M : ℝ}
    (hM : ∀ x, |deriv p x| ≤ M) {θ : ℝ} (hθ : 0 < p θ) :
    (∀ s t, |p s - p t| ≤ M * |s - t|) ∧
    HasStrictDerivAt (fun x => Real.log (p x)) (deriv p θ / p θ) θ :=
  ReputationExit.c1_prior_regular_main p hp hM hθ
