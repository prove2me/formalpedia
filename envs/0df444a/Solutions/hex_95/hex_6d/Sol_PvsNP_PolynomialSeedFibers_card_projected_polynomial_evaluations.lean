-- Prove2me | solution 1 for PvsNP.PolynomialSeedFibers.card_projected_polynomial_evaluations
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T14:22:39.672273+00:00
-- url     : https://prove2.me/submissions/e74155c5-5fb4-41a0-9543-046794751093

import Mathlib

set_option autoImplicit false

namespace PvsNP.PolynomialSeedFibers

open scoped BigOperators
open Polynomial

variable {F : Type*} [Field F]

def evaluate {terms : ℕ} (coefficients : Fin terms → F) (point : F) : F :=
  ∑ i, coefficients i * point ^ (i : ℕ)

private theorem eval_degreeLT {t : ℕ} (a : Fin t → F) (x : F) :
    ((degreeLTEquiv F t).symm a : Polynomial F).eval x = evaluate a x := by
  let p := (degreeLTEquiv F t).symm a
  change p.val.eval x = evaluate a x
  rw [eval_eq_sum_degreeLTEquiv p.property]
  simp [p, evaluate]

private theorem eval_nodes_bijective {t : ℕ} (nodes : Fin t → F)
    (distinct : Function.Injective nodes) :
    Function.Bijective (fun coeff i => evaluate coeff (nodes i) :
      (Fin t → F) → (Fin t → F)) := by
  constructor
  · intro a b same
    let p := (degreeLTEquiv F t).symm a
    let q := (degreeLTEquiv F t).symm b
    let values := fun i => evaluate b (nodes i)
    have pdeg : p.val.degree < ↑((Finset.univ : Finset (Fin t)).card) := by
      simpa using mem_degreeLT.mp p.property
    have qdeg : q.val.degree < ↑((Finset.univ : Finset (Fin t)).card) := by
      simpa using mem_degreeLT.mp q.property
    have pEq := Lagrange.eq_interpolate_of_eval_eq (s := Finset.univ) values
      distinct.injOn pdeg (fun i _ => (eval_degreeLT a (nodes i)).trans (congrFun same i))
    have qEq := Lagrange.eq_interpolate_of_eval_eq (s := Finset.univ) values
      distinct.injOn qdeg (fun i _ => eval_degreeLT b (nodes i))
    exact (degreeLTEquiv F t).symm.injective (Subtype.ext (pEq.trans qEq.symm))
  · intro values
    let p := Lagrange.interpolate (Finset.univ : Finset (Fin t)) nodes values
    have deg : p.degree < ↑t := by
      simpa [p] using Lagrange.degree_interpolate_lt (s := Finset.univ) values distinct.injOn
    let a := degreeLTEquiv F t ⟨p, mem_degreeLT.mpr deg⟩
    refine ⟨a, funext fun i => ?_⟩
    change evaluate a (nodes i) = values i
    rw [← eval_degreeLT]
    dsimp only [a]
    rw [LinearEquiv.symm_apply_apply]
    exact Lagrange.eval_interpolate_at_node (s := Finset.univ) values distinct.injOn (Finset.mem_univ i)

def evaluateTail {t r : ℕ} (coefficients : Fin r → F) (point : F) : F :=
  ∑ i, coefficients i * point ^ (t + (i : ℕ))

private theorem evaluate_split {t r : ℕ} (a : Fin (t+r) → F) (x : F) :
    evaluate a x = evaluate (fun i : Fin t => a (Fin.castAdd r i)) x +
      evaluateTail (t := t) (fun i : Fin r => a (Fin.natAdd t i)) x := by
  unfold evaluate evaluateTail
  rw [Fin.sum_univ_add]
  rfl

/-- Values at distinct points and the higher coefficients give alternative coordinates
for a coefficient array. -/
noncomputable def valuesTailEquiv {t r : ℕ} (nodes : Fin t → F)
    (distinct : Function.Injective nodes) :
    (Fin (t + r) → F) ≃ (Fin t → F) × (Fin r → F) := by
  let head : (Fin t → F) ≃ (Fin t → F) := Equiv.ofBijective
    (fun coeff i => evaluate coeff (nodes i)) (eval_nodes_bijective nodes distinct)
  refine {
    toFun := fun a => (fun i => evaluate a (nodes i), fun i => a (Fin.natAdd t i))
    invFun := fun pair =>
      Fin.addCases (head.symm (fun i => pair.1 i - evaluateTail (t := t) pair.2 (nodes i))) pair.2
    left_inv := ?_
    right_inv := ?_
  }
  · intro a
    have low : head.symm (fun i => evaluate a (nodes i) -
        evaluateTail (t := t) (fun i : Fin r => a (Fin.natAdd t i)) (nodes i)) =
        (fun i : Fin t => a (Fin.castAdd r i)) := by
      apply head.injective
      rw [Equiv.apply_symm_apply]
      funext i
      change _ = evaluate (fun i : Fin t => a (Fin.castAdd r i)) (nodes i)
      rw [evaluate_split (t := t) (r := r), add_sub_cancel_right]
    funext i
    simp only [low, Fin.addCases_castAdd_natAdd]
  · intro pair
    apply Prod.ext
    · funext i
      have h := congrFun (head.apply_symm_apply
        (fun i => pair.1 i - evaluateTail (t := t) pair.2 (nodes i))) i
      change evaluate (head.symm
        (fun i => pair.1 i - evaluateTail (t := t) pair.2 (nodes i))) (nodes i) = _ at h
      change evaluate (Fin.addCases _ _) (nodes i) = pair.1 i
      rw [evaluate_split (t := t) (r := r)]
      simp only [Fin.addCases_left, Fin.addCases_right]
      rw [h, sub_add_cancel]
    · funext i
      exact Fin.addCases_right (m := t) (n := r) (motive := fun _ => F)
        (left := head.symm (fun i => pair.1 i - evaluateTail (t := t) pair.2 (nodes i)))
        (right := pair.2) i

/-- Every requested vector of evaluations has the same number of coefficient
vectors, including evaluations of the zero-width vector. -/
theorem card_value_fiber [Fintype F] {t r : ℕ} (nodes : Fin t → F)
    (distinct : Function.Injective nodes) (values : Fin t → F) :
    Nat.card {a : Fin (t+r) → F // (fun i => evaluate a (nodes i)) = values} =
      Fintype.card F ^ r := by
  classical
  let e := valuesTailEquiv (r := r) nodes distinct
  let tail : {p : (Fin t → F) × (Fin r → F) // p.1 = values} ≃ (Fin r → F) :=
    { toFun := fun p => p.val.2
      invFun := fun b => ⟨(values,b),rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext p.property.symm rfl)
      right_inv := fun _ => rfl }
  let g : {a : Fin (t+r) → F // (fun i => evaluate a (nodes i)) = values} ≃
      (Fin r → F) := (e.subtypeEquivOfSubtype (p := fun p => p.1 = values)).trans tail
  rw [Nat.card_congr g, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

/-- Coordinatewise projection preserves exact uniformity whenever the projection
has constant fibers. This form fits a binary-basis prefix projection. -/
theorem card_projected_value_fiber [Fintype F] {A : Type*} {t r h : ℕ}
    (nodes : Fin t → F) (distinct : Function.Injective nodes)
    (project : F → A) (values : Fin t → A)
    (uniform : ∀ i, Nat.card {x : F // project x = values i} = h) :
    Nat.card {a : Fin (t+r) → F // (fun i => project (evaluate a (nodes i))) = values} =
      h ^ t * Fintype.card F ^ r := by
  classical
  let e := valuesTailEquiv (r := r) nodes distinct
  let pairs : {p : (Fin t → F) × (Fin r → F) // (fun i => project (p.1 i)) = values} ≃
      ((i : Fin t) → {x : F // project x = values i}) × (Fin r → F) :=
    { toFun := fun p => (fun i => ⟨p.val.1 i, congrFun p.property i⟩, p.val.2)
      invFun := fun b => ⟨(fun i => (b.1 i).val, b.2), funext fun i => (b.1 i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let g : {a : Fin (t+r) → F // (fun i => project (evaluate a (nodes i))) = values} ≃
      ((i : Fin t) → {x : F // project x = values i}) × (Fin r → F) :=
    (e.subtypeEquivOfSubtype (p := fun p => (fun i => project (p.1 i)) = values)).trans pairs
  have hc (i : Fin t) : Fintype.card {x : F // project x = values i} = h := by
    simpa only [Nat.card_eq_fintype_card] using uniform i
  rw [Nat.card_congr g, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_pi,
    Fintype.card_fun, Fintype.card_fin]
  simp [hc]

omit [Field F] in
/-- Retaining the first group of digit coordinates has a fiber given
by the unrestricted second group. -/
theorem card_coordinate_fiber {B : Type*} [Fintype B] {a b : ℕ}
    (coordinates : F ≃ (Fin a → B) × (Fin b → B)) (value : Fin a → B) :
    Nat.card {x : F // (coordinates x).1 = value} = Fintype.card B ^ b := by
  let tail : {p : (Fin a → B) × (Fin b → B) // p.1 = value} ≃ (Fin b → B) :=
    { toFun := fun p => p.val.2
      invFun := fun z => ⟨(value,z),rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext p.property.symm rfl)
      right_inv := fun _ => rfl }
  exact (Nat.card_congr ((coordinates.subtypeEquivOfSubtype
    (p := fun p => p.1 = value)).trans tail)).trans (by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin])

/-- Every specified tuple of projected coefficient evaluations occurs equally
often when the field coordinates are split into kept and discarded digits. -/
theorem card_coordinate_values [Fintype F] {B : Type*} [Fintype B] {t r a b : ℕ}
    (nodes : Fin t → F) (distinct : Function.Injective nodes)
    (coordinates : F ≃ (Fin a → B) × (Fin b → B)) (values : Fin t → Fin a → B) :
    Nat.card {p : Fin (t+r) → F // (fun i => (coordinates (evaluate p (nodes i))).1) = values} =
      Fintype.card B ^ (b*t) * Fintype.card F ^ r := by
  rw [pow_mul]
  exact card_projected_value_fiber nodes distinct (fun x => (coordinates x).1) values
    (fun i => card_coordinate_fiber coordinates (values i))

end PvsNP.PolynomialSeedFibers

open scoped BigOperators

theorem solution
    {F B : Type} [Field F] [Fintype F] [Fintype B] {t r a b : ℕ}
    (nodes : Fin t → F) (distinct : Function.Injective nodes)
    (coordinates : F ≃ (Fin a → B) × (Fin b → B)) (values : Fin t → Fin a → B) :
    Nat.card {p : Fin (t+r) → F //
      (fun i => (coordinates (∑ j, p j * nodes i ^ (j : ℕ))).1) = values} =
      Fintype.card B ^ (b*t) * Fintype.card F ^ r := by
  simpa only [PvsNP.PolynomialSeedFibers.evaluate] using
    PvsNP.PolynomialSeedFibers.card_coordinate_values nodes distinct coordinates values

#print axioms solution
