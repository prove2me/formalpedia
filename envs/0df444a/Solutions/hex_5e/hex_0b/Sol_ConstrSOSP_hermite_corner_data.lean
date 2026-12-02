-- Prove2me | solution 1 for ConstrSOSP.hermite_corner_data
-- status  : ACCEPTED   (prove)
-- author  : @YhuiYin
-- created : 2026-12-01T09:29:43.507229+00:00
-- url     : https://prove2.me/submissions/9981a8db-b82f-4b74-8259-a055bfd7308d

import Mathlib
import Definitions.hex_f6.hex_d6.Def_ConstrSOSP_fsigma

namespace ConstrSOSP

private theorem degreeProof (σ : ℝ) (z ξ η : Fin 2 → Fin 2 → ℝ) :
    ∃ c : Fin 6 → Fin 6 → ℝ, ∀ x y : ℝ,
      fsigma σ z ξ η x y = ∑ i : Fin 6, ∑ j : Fin 6, c i j * x ^ (i : ℕ) * y ^ (j : ℕ) := by
  let U (f : ℝ → ℝ) := ∃ a : Fin 6 → ℝ, ∀ t, f t = ∑ i, a i * t ^ (i : ℕ)
  let V (f : ℝ → ℝ → ℝ) := ∃ c : Fin 6 → Fin 6 → ℝ, ∀ x y,
    f x y = ∑ i, ∑ j, c i j * x ^ (i : ℕ) * y ^ (j : ℕ)
  have tensor {f g : ℝ → ℝ} (r : ℝ) (hf : U f) (hg : U g) :
      V (fun x y => r * f x * g y) := by
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    refine ⟨fun i j => r * a i * b j, fun x y => ?_⟩
    simp only [ha, hb]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have add {f g : ℝ → ℝ → ℝ} (hf : V f) (hg : V g) :
      V (fun x y => f x y + g x y) := by
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    refine ⟨fun i j => a i j + b i j, fun x y => ?_⟩
    simp only [ha, hb, add_mul, Finset.sum_add_distrib]
  let h := fun s : ℝ => 6 * s ^ 5 - 15 * s ^ 4 + 10 * s ^ 3
  let b := fun (i : Fin 2) (s : ℝ) => if i = 0 then 1 - h s else h s
  let w := fun (i : Fin 2) (s : ℝ) => if i = 0 then s - 6*s^3 + 8*s^4 - 3*s^5
    else -4*s^3 + 7*s^4 - 3*s^5
  let q := fun s : ℝ => s^2 * (1-s)^2
  have evalSix (a b c d e f t : ℝ) :
      (∑ i : Fin 6, (![a,b,c,d,e,f] : Fin 6 → ℝ) i * t ^ (i : ℕ)) =
        a*t^0 + b*t^1 + c*t^2 + d*t^3 + e*t^4 + f*t^5 := by
    rw [Fin.sum_univ_six]
    rfl
  have bu (i : Fin 2) : U (b i) := by
    by_cases hi : i = 0
    · refine ⟨![1,0,0,-10,15,-6], fun t => ?_⟩
      norm_num [b, h, hi, evalSix]
      ring
    · refine ⟨![0,0,0,10,-15,6], fun t => ?_⟩
      norm_num [b, h, hi, evalSix]
      ring
  have wu (i : Fin 2) : U (w i) := by
    by_cases hi : i = 0
    · refine ⟨![0,1,0,-6,8,-3], fun t => ?_⟩
      norm_num [w, hi, evalSix]
      ring
    · refine ⟨![0,0,0,-4,7,-3], fun t => ?_⟩
      norm_num [w, hi, evalSix]
      ring
  have qu : U q := by
    refine ⟨![0,0,1,-2,1,0], fun t => ?_⟩
    norm_num [q, evalSix]
    ring
  have oneU : U (fun _ => 1) := by
    refine ⟨![1,0,0,0,0,0], fun t => ?_⟩
    norm_num [evalSix]
  have term (i j : Fin 2) := add (add (tensor (z i j) (bu i) (bu j))
    (tensor (ξ i j) (wu i) (bu j))) (tensor (η i j) (bu i) (wu j))
  have remainder := add (tensor (σ / 2) qu oneU) (tensor (σ / 2) oneU qu)
  simpa only [fsigma, Fin.sum_univ_two, b, h, w, q, mul_add, mul_one] using
    (add (add (add (term 0 0) (term 0 1)) (add (term 1 0) (term 1 1))) remainder)

end ConstrSOSP

open ConstrSOSP
namespace HermiteCornerAux
open Polynomial

private noncomputable def p (v g : Fin 2 → ℝ) (t : ℝ) : Polynomial ℝ :=
  monomial 0 (v 0) + monomial 1 (g 0) + monomial 2 (t / 2) +
  monomial 3 (10 * (v 1 - v 0) - 6 * g 0 - 4 * g 1 - t) +
  monomial 4 (-15 * (v 1 - v 0) + 8 * g 0 + 7 * g 1 + t / 2) +
  monomial 5 (6 * (v 1 - v 0) - 3 * g 0 - 3 * g 1)

private noncomputable def H (v g : Fin 2 → ℝ) (t s : ℝ) : ℝ :=
  (p v g t).eval s

private theorem jet0 (v g : Fin 2 → ℝ) (t : ℝ) (i : Fin 2) :
    H v g t (i : ℕ) = v i := by
  fin_cases i <;> norm_num [H, p, eval_monomial]
  all_goals ring

private theorem jet1 (v g : Fin 2 → ℝ) (t : ℝ) (i : Fin 2) :
    deriv (H v g t) (i : ℕ) = g i := by
  change deriv (fun x => (p v g t).eval x) _ = _
  rw [Polynomial.deriv]
  fin_cases i <;> norm_num [p, derivative_monomial, eval_monomial]
  all_goals ring

private theorem jet2 (v g : Fin 2 → ℝ) (t : ℝ) (i : Fin 2) :
    deriv (deriv (H v g t)) (i : ℕ) = t := by
  have e : deriv (H v g t) = fun x => (p v g t).derivative.eval x :=
    funext fun x => (p v g t).deriv
  rw [e, Polynomial.deriv]
  fin_cases i <;> norm_num [p, derivative_monomial, eval_monomial]
  all_goals ring

end HermiteCornerAux

open HermiteCornerAux

private theorem cornerProof (σ : ℝ) (z ξ η : Fin 2 → Fin 2 → ℝ) :
    ∀ i j : Fin 2,
      fsigma σ z ξ η (i : ℕ) (j : ℕ) = z i j ∧
      deriv (fun x => fsigma σ z ξ η x (j : ℕ)) (i : ℕ) = ξ i j ∧
      deriv (fun y => fsigma σ z ξ η (i : ℕ) y) (j : ℕ) = η i j ∧
      deriv (deriv (fun x => fsigma σ z ξ η x (j : ℕ))) (i : ℕ) = σ ∧
      deriv (deriv (fun y => fsigma σ z ξ η (i : ℕ) y)) (j : ℕ) = σ ∧
      deriv (fun y => deriv (fun x => fsigma σ z ξ η x y) (i : ℕ)) (j : ℕ) = 0 ∧
      deriv (deriv (fun y => deriv (fun x => fsigma σ z ξ η x y) (i : ℕ))) (j : ℕ) = 0 ∧
      deriv (fun y => deriv (deriv (fun x => fsigma σ z ξ η x y)) (i : ℕ)) (j : ℕ) = 0 ∧
      deriv (deriv (fun y => deriv (deriv (fun x => fsigma σ z ξ η x y)) (i : ℕ))) (j : ℕ) = 0 := by
  let v (i : Fin 2) := H (z i) (η i) σ
  let g (i : Fin 2) := H (ξ i) (fun _ => 0) 0
  have hx (y : ℝ) : (fun x => fsigma σ z ξ η x y) =
      H (fun i => v i y) (fun i => g i y) σ := by
    funext x
    simp [fsigma, Fin.sum_univ_two, v, g, H, p, Polynomial.eval_monomial]
    ring
  intro i j
  have vx : (fun y => fsigma σ z ξ η (i : ℕ) y) = v i := by
    funext y
    exact (congrFun (hx y) _).trans (jet0 _ _ _ i)
  have gx : (fun y => deriv (fun x => fsigma σ z ξ η x y) (i : ℕ)) = g i := by
    funext y
    rw [hx, jet1]
  have sx : (fun y => deriv (deriv (fun x => fsigma σ z ξ η x y)) (i : ℕ)) =
      fun _ => σ := by
    funext y
    rw [hx, jet2]
  refine ⟨(congrFun vx _).trans (jet0 _ _ _ j), (congrFun gx _).trans (jet0 _ _ _ j),
    ?_, congrFun sx _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [vx]; exact jet1 _ _ _ j
  · rw [vx]; exact jet2 _ _ _ j
  · rw [gx]; exact jet1 _ _ _ j
  · rw [gx]; exact jet2 _ _ _ j
  · rw [sx]; simp
  · rw [sx]; simp

open ConstrSOSP

theorem solution (σ : ℝ) (z ξ η : Fin 2 → Fin 2 → ℝ) :
    (∃ c : Fin 6 → Fin 6 → ℝ, ∀ x y : ℝ,
      fsigma σ z ξ η x y = ∑ i : Fin 6, ∑ j : Fin 6, c i j * x ^ (i : ℕ) * y ^ (j : ℕ)) ∧
    ∀ i j : Fin 2,
      fsigma σ z ξ η (i : ℕ) (j : ℕ) = z i j ∧
      deriv (fun x => fsigma σ z ξ η x (j : ℕ)) (i : ℕ) = ξ i j ∧
      deriv (fun y => fsigma σ z ξ η (i : ℕ) y) (j : ℕ) = η i j ∧
      deriv (deriv (fun x => fsigma σ z ξ η x (j : ℕ))) (i : ℕ) = σ ∧
      deriv (deriv (fun y => fsigma σ z ξ η (i : ℕ) y)) (j : ℕ) = σ ∧
      deriv (fun y => deriv (fun x => fsigma σ z ξ η x y) (i : ℕ)) (j : ℕ) = 0 ∧
      deriv (deriv (fun y => deriv (fun x => fsigma σ z ξ η x y) (i : ℕ))) (j : ℕ) = 0 ∧
      deriv (fun y => deriv (deriv (fun x => fsigma σ z ξ η x y)) (i : ℕ)) (j : ℕ) = 0 ∧
      deriv (deriv (fun y => deriv (deriv (fun x => fsigma σ z ξ η x y)) (i : ℕ))) (j : ℕ) = 0 :=
  ⟨degreeProof σ z ξ η, cornerProof σ z ξ η⟩
