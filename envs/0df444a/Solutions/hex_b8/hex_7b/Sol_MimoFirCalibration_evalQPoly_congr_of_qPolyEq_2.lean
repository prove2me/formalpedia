-- Prove2me | solution 2 for MimoFirCalibration.evalQPoly_congr_of_qPolyEq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T21:00:00.065878+00:00
-- url     : https://prove2.me/submissions/5e67aa2f-e252-4a3d-83a0-e8dc8f188a8f

import Definitions.hex_8e.hex_49.Def_MimoFirCalibration_82XVWG
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open MimoFirCalibration

theorem qAdd_congr' {a a' b b' : Q} (h1 : qEq a a') (h2 : qEq b b') :
    qEq (qAdd a b) (qAdd a' b') := by
  unfold qEq qAdd at *
  simp only [Nat.cast_mul]
  linear_combination (b.den * b'.den : Int) * h1 + (a.den * a'.den : Int) * h2

theorem qMul_congr' {a a' b b' : Q} (h1 : qEq a a') (h2 : qEq b b') :
    qEq (qMul a b) (qMul a' b') := by
  unfold qEq qMul at *
  simp only [Nat.cast_mul]
  linear_combination (b.num * b'.den : Int) * h1 + (a'.num * a.den : Int) * h2

theorem qEq_refl' (a : Q) : qEq a a := rfl

theorem qEq_symm' {a b : Q} (h : qEq a b) : qEq b a := by
  unfold qEq at *; exact h.symm

theorem qEq_trans' {a b c : Q} (h1 : qEq a b) (h2 : qEq b c) : qEq a c := by
  unfold qEq at *
  have hb : (0:Int) < b.den := by exact_mod_cast b.den_pos
  have : (a.num * c.den : Int) * b.den = c.num * a.den * b.den := by
    linear_combination (c.den : Int) * h1 + (a.den : Int) * h2
  exact mul_right_cancel₀ (ne_of_gt hb) this

theorem evalQPoly_zero_of_coeffs : ∀ (p : QPoly), (∀ k, qEq (qPolyCoeffAt p k) qZero) →
    ∀ x : Q, qEq (evalQPoly p x) qZero
  | [], _, x => rfl
  | c :: cs, h, x => by
    have hc : qEq c qZero := h 0
    have ih := evalQPoly_zero_of_coeffs cs (fun k => h (k+1)) x
    show qEq (qAdd c (qMul x (evalQPoly cs x))) qZero
    have h3 : qEq (qAdd c (qMul x (evalQPoly cs x))) (qAdd qZero (qMul x qZero)) :=
      qAdd_congr' hc (qMul_congr' (qEq_refl' x) ih)
    refine qEq_trans' h3 ?_
    unfold qEq qAdd qMul qZero qOfInt
    simp

theorem solution : ∀ (p q : QPoly), qPolyEq p q →
    ∀ x : Q, qEq (evalQPoly p x) (evalQPoly q x) := by
  intro p
  induction p with
  | nil =>
    intro q h x
    have : ∀ k, qEq (qPolyCoeffAt q k) qZero := fun k => qEq_symm' (h k)
    exact qEq_symm' (evalQPoly_zero_of_coeffs q this x)
  | cons c cs ih =>
    intro q h x
    cases q with
    | nil =>
      have : ∀ k, qEq (qPolyCoeffAt (c :: cs) k) qZero := fun k => h k
      exact evalQPoly_zero_of_coeffs _ this x
    | cons d ds =>
      have hc : qEq c d := h 0
      have ht : qPolyEq cs ds := fun k => h (k+1)
      exact qAdd_congr' hc (qMul_congr' (qEq_refl' x) (ih ds ht x))
