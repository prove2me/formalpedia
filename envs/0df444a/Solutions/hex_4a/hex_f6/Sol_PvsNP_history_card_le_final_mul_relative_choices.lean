-- Prove2me | solution 1 for PvsNP.history_card_le_final_mul_relative_choices
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T21:36:21.418449+00:00
-- url     : https://prove2.me/submissions/ece5fb22-e0f7-4baf-8ef5-051d38635774

import Mathlib

set_option autoImplicit false

theorem solution {State Choice : Type*}
    [Fintype State] [Fintype Choice] (rounds : ℕ)
    (initial : State → State)
    (decode : Fin rounds → State → Choice → State → State) :
    Nat.card {path : Fin (rounds + 1) → State //
      path 0 = initial (path (Fin.last rounds)) ∧
        ∀ i : Fin rounds, ∃ choice : Choice,
          path i.succ = decode i (path i.castSucc) choice (path (Fin.last rounds))} ≤
      Fintype.card State * Fintype.card Choice ^ rounds := by
  classical
  let History := {path : Fin (rounds + 1) → State //
    path 0 = initial (path (Fin.last rounds)) ∧
      ∀ i : Fin rounds, ∃ choice : Choice,
        path i.succ = decode i (path i.castSucc) choice (path (Fin.last rounds))}
  let label (path : History) (i : Fin rounds) := (path.prop.2 i).choose
  let encode (path : History) : State × (Fin rounds → Choice) :=
    (path.val (Fin.last rounds), label path)
  have inject : Function.Injective encode := by
    intro a b same
    have finalEq : a.val (Fin.last rounds) = b.val (Fin.last rounds) :=
      congrArg Prod.fst same
    have labelEq (i : Fin rounds) : label a i = label b i :=
      congrFun (congrArg Prod.snd same) i
    apply Subtype.ext
    funext j
    refine Fin.induction ?_ (fun i ih => ?_) j
    · exact a.prop.1.trans ((congrArg initial finalEq).trans b.prop.1.symm)
    · calc
        _ = decode i (a.val i.castSucc) (label a i) (a.val (Fin.last rounds)) :=
          (a.prop.2 i).choose_spec
        _ = decode i (b.val i.castSucc) (label b i) (b.val (Fin.last rounds)) := by
          rw [ih, labelEq i, finalEq]
        _ = _ := (b.prop.2 i).choose_spec.symm
  calc
    _ ≤ Nat.card (State × (Fin rounds → Choice)) := Nat.card_le_card_of_injective encode inject
    _ = _ := by rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]

#print axioms solution
