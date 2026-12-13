-- Prove2me | solution 1 for RefractedLevy2010.Bridges.simplePolynomialPartialFractions
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:43:19.404838+00:00
-- url     : https://prove2.me/submissions/e065e5dc-6b76-4e81-91ac-948e576e8af1

import Mathlib

open Set Polynomial Finset
open scoped BigOperators Polynomial
noncomputable section

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (θ : ι → ℝ)
    (hθ : Function.Injective θ) (P : ℝ[X]) (hP : P.degree < (Fintype.card ι : WithBot ℕ))
    (c : ℝ) (hc : c ≠ 0) (t : ℝ) (ht : ∀ i, t ≠ θ i) :
    let Q := C c * Lagrange.nodal Finset.univ θ
    P.eval t / Q.eval t =
      ∑ i, (P.eval (θ i) / Q.derivative.eval (θ i))/(t-θ i) := by
  intro Q
  let s : Finset ι := Finset.univ
  have hi : Set.InjOn θ (s : Set ι) := hθ.injOn
  have hd : P.degree < #s := by simpa [s] using hP
  have hn : (Lagrange.nodal s θ).eval t ≠ 0 :=
    Lagrange.eval_nodal_not_at_node (fun i _ => ht i)
  have hp := congrArg (Polynomial.eval t) (Lagrange.eq_interpolate hi hd)
  rw [Lagrange.eval_interpolate_not_at_node _ (fun i _ => ht i)] at hp
  have he (i : ι) : Q.derivative.eval (θ i) =
      c*(Lagrange.nodal s θ).derivative.eval (θ i) := by
    simp [Q,s,derivative_mul]
  have htQ : Q.eval t = c*(Lagrange.nodal s θ).eval t := by simp [Q,s]
  rw [htQ,hp]
  rw [show (Lagrange.nodal s θ).eval t *
    (∑ i ∈ s,Lagrange.nodalWeight s θ i*(t-θ i)⁻¹*P.eval (θ i)) /
        (c*(Lagrange.nodal s θ).eval t) =
      (∑ i ∈ s,Lagrange.nodalWeight s θ i*(t-θ i)⁻¹*P.eval (θ i))/c from by
        field_simp [hc,hn]]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi'
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal hi',he,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
  ring
