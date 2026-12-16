-- Prove2me | solution 1 for AoP005.schwartz_polynomial_hamiltonian
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T17:38:05.780478+00:00
-- url     : https://prove2.me/submissions/bb2f1a8a-ee5e-488d-9790-183dc07842da

import Mathlib
namespace AoP005
theorem _root_.solution :
    (∀ (n : ℕ) (p : MvPolynomial (Fin n) ℝ) (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ),
      ∃ g : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ, ∀ x, g x = (p.eval x : ℂ) * f x) ∧
    (∀ (n : ℕ) (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ) (v : EuclideanSpace ℝ (Fin n)),
      ∃ g : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ, ∀ x, g x = fderiv ℝ (⇑f) x v) := by
  refine ⟨fun n p f => ?_, fun n f v => ?_⟩
  · have hT : ∀ q : MvPolynomial (Fin n) ℝ,
        Function.HasTemperateGrowth (fun x : EuclideanSpace ℝ (Fin n) => ((q.eval x : ℝ) : ℂ)) := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C a =>
        simp only [MvPolynomial.eval_C]
        exact Function.HasTemperateGrowth.const _
      | add p q hp hq =>
        simp only [map_add, Complex.ofReal_add]
        exact hp.add hq
      | mul_X p i hp =>
        simp only [map_mul, MvPolynomial.eval_X, Complex.ofReal_mul]
        have hi : Function.HasTemperateGrowth (fun x : EuclideanSpace ℝ (Fin n) => ((x i : ℝ) : ℂ)) :=
          (Complex.ofRealCLM.comp (EuclideanSpace.proj i)).hasTemperateGrowth
        exact hp.mul hi
    refine ⟨SchwartzMap.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin n) => ((p.eval x : ℝ) : ℂ)) f, fun x => ?_⟩
    rw [SchwartzMap.smulLeftCLM_apply_apply (hT p), smul_eq_mul]
  · exact ⟨SchwartzMap.evalCLM ℝ (EuclideanSpace ℝ (Fin n)) ℂ v (SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin n)) ℂ f),
      fun x => by rw [SchwartzMap.evalCLM_apply_apply, SchwartzMap.fderivCLM_apply]⟩
end AoP005
