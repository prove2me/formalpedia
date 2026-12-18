-- Prove2me | solution 1 for P06_SelectorObstruction
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T10:31:36.549381+00:00
-- url     : https://prove2.me/submissions/db81fe1f-e88f-4f4f-a827-fbdb8af13fec

import Definitions.hex_0e.hex_8b.Def_P06_SelectorObstructionModel

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Ring

noncomputable section

namespace SelectorOrder


theorem exists_last_core_position {m : Nat} (core : Fin m → Prop)
    [DecidablePred core] (hne : ∃ p, core p) :
    ∃ p : Fin m, core p ∧ ∀ q, core q → q ≤ p := by
  let s := positions core
  have hs : s.Nonempty := by
    rcases hne with ⟨p, hp⟩
    exact ⟨p, by simp [s, positions, hp]⟩
  refine ⟨s.max' hs, ?_, ?_⟩
  · have hm : s.max' hs ∈ s := Finset.max'_mem s hs
    simpa [s, positions] using hm
  · intro q hq
    apply Finset.le_max' s q
    simpa [s, positions] using hq



theorem core_before_last {m : Nat} (core : Fin m → Prop)
    [DecidablePred core] (p : Fin m)
    (hmax : ∀ q, core q → q ≤ p) :
    ∀ q, core q → q ≠ p → q < p := by
  intro q hq hne
  exact lt_of_le_of_ne (hmax q hq) hne



theorem first_failure_at_last_core_iff {m : Nat} {A : Type}
    (core : Fin m → Prop) [DecidablePred core] (pass : A → Fin m → Prop)
    (p : Fin m) (x : A) (hp : core p)
    (hmax : ∀ q, core q → q ≤ p) :
    firstFailureAt pass p x ↔
      coreSelectorAt core pass p x ∧
        (∀ q, q < p → ¬ core q → pass x q) := by
  constructor
  · rintro ⟨hall, hfail⟩
    refine ⟨⟨hp, hfail, ?_⟩, ?_⟩
    · intro q hq hqp
      exact hall q (core_before_last core p hmax q hq (ne_of_lt hqp))
    · intro q hq hnot
      exact hall q hq
  · rintro ⟨⟨_, hfail, hcore⟩, hnoncore⟩
    refine ⟨?_, hfail⟩
    intro q hq
    by_cases hqcore : core q
    · exact hcore q hqcore hq
    · exact hnoncore q hq hqcore




theorem first_failure_singleton_of_core
    {m : Nat} {A : Type} (core : Fin m → Prop) [DecidablePred core]
    (pass : A → Fin m → Prop) (p : Fin m) (w : A)
    (hp : core p) (hmax : ∀ q, core q → q ≤ p)
    (hsingle : ∀ x, coreSelectorAt core pass p x ↔ x = w)
    (hreverse : ∀ q, q < p → ¬ core q → pass w q) :
    ∀ x, firstFailureAt pass p x ↔ x = w := by
  intro x
  rw [first_failure_at_last_core_iff core pass p x hp hmax]
  constructor
  · rintro ⟨hcore, _⟩
    exact (hsingle x).mp hcore
  · intro hx
    subst x
    exact ⟨(hsingle w).mpr rfl, hreverse⟩

#print axioms SelectorOrder.exists_last_core_position
#print axioms SelectorOrder.first_failure_at_last_core_iff
#print axioms SelectorOrder.first_failure_singleton_of_core
end SelectorOrder








namespace SelectorPartial

theorem adjacent_violation_sum (a b : F₂) :
    forwardViolation a b + reverseViolation a b = a + b := by
  fin_cases a <;> fin_cases b <;> decide


theorem sum_adjacent (f : Nat → F₂) (k : Nat) :
    (∑ i ∈ Finset.range k, (f i + f (i + 1))) = f 0 + f k := by
  induction k with
  | zero =>
      simpa using (ZModModule.add_self (f 0)).symm
  | succ k ih =>
      rw [Finset.sum_range_succ]
      rw [ih]
      calc
        f 0 + f k + (f k + f (k + 1)) =
            f 0 + (f k + f k) + f (k + 1) := by simp only [add_assoc]
        _ = f 0 + f (k + 1) := by
          rw [ZModModule.add_self]
          simp




theorem degree_one_ips_identity (n : Nat) (_hn : 2 ≤ n) (x : Nat → F₂) :
    (∑ i ∈ Finset.range (n - 1),
      (forwardViolation (x i) (x (i + 1)) +
       reverseViolation (x i) (x (i + 1)))) +
      (1 - x 0) + x (n - 1) = 1 := by
  have hsum : (∑ i ∈ Finset.range (n - 1), (x i + x (i + 1))) =
      x 0 + x (n - 1) := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using sum_adjacent x (n - 1)
  rw [Finset.sum_congr rfl (by intro i hi; exact adjacent_violation_sum _ _)]
  rw [hsum]
  simp only [sub_eq_add_neg, ZModModule.neg_eq_self]
  calc
    x 0 + x (n - 1) + (1 + x 0) + x (n - 1) =
        (x 0 + x 0) + (x (n - 1) + x (n - 1)) + 1 := by ac_rfl
    _ = 1 := by
      rw [ZModModule.add_self, zero_add, ZModModule.add_self]
      simp


theorem forward_witness_left_unit (i : Nat) :
    forwardDeletionWitness i 0 := by
  simp [forwardDeletionWitness]

theorem forward_witness_right_unit (i n : Nat) (hi : i + 1 < n) :
    ¬ forwardDeletionWitness i (n - 1) := by
  simp [forwardDeletionWitness]
  omega

theorem forward_witness_other_forward (i j : Nat)
    (hji : j ≠ i) :
    forwardDeletionWitness i j →
      forwardDeletionWitness i (j + 1) := by
  simp only [forwardDeletionWitness]
  omega

theorem forward_witness_all_reverse (i j : Nat) :
    forwardDeletionWitness i (j + 1) →
      forwardDeletionWitness i j := by
  simp only [forwardDeletionWitness]
  omega
theorem forward_witness_fails_deleted_edge (i : Nat) :
    forwardDeletionWitness i i ∧
      ¬ forwardDeletionWitness i (i + 1) := by
  simp [forwardDeletionWitness]


theorem deleted_forward_core_unique (n i : Nat) (hi : i + 1 < n)
    (x : Nat → Prop) (hleft : x 0) (hright : ¬ x (n - 1))
    (hedge : ∀ j, j + 1 < n → j ≠ i → x j → x (j + 1)) :
    ∀ j, j < n → (x j ↔ forwardDeletionWitness i j) := by
  have hpref : ∀ j, j ≤ i → x j := by
    intro j hji
    induction j with
    | zero =>
        simpa using hleft
    | succ j ih =>
        have hjle : j ≤ i := by omega
        have hjneq : j ≠ i := by omega
        exact hedge j (by omega) hjneq (ih hjle)
  have hchain (j : Nat) (hij : i < j) (hjn : j < n) :
      ∀ t, j ≤ t → t < n → x j → x t := by
    intro t hjt htn
    induction t with
    | zero =>
        have : j = 0 := by omega
        subst j
        intro hx
        exact hx
    | succ t ih =>
        by_cases hEq : j = t + 1
        · subst j
          intro hx
          exact hx
        · have hjt' : j ≤ t := by omega
          intro hx
          have hxt : x t := ih hjt' (by omega) hx
          exact hedge t (by omega) (by omega) hxt
  have hfalse : ∀ j, i < j → j < n → ¬ x j := by
    intro j hij hjn hx
    have hend : x (n - 1) :=
      hchain j hij hjn (n - 1) (by omega) (by omega) hx
    exact hright hend
  intro j hjn
  constructor
  · intro hx
    by_contra hji
    change ¬ j ≤ i at hji
    have hij : i < j := by omega
    exact hfalse j hij hjn hx
  · intro hji
    exact hpref j (by simpa [forwardDeletionWitness] using hji)

#print axioms SelectorPartial.deleted_forward_core_unique

theorem forward_core_selector_singleton (n i : Nat) (hi : i + 1 < n)
    (x : Nat → Prop) :
    forwardCoreSelector n i x ↔
      ∀ j, j < n → (x j ↔ forwardDeletionWitness i j) := by
  constructor
  · intro hs
    rcases hs with ⟨hleft, hright, hedge, _, _⟩
    exact deleted_forward_core_unique n i hi x hleft hright hedge
  · intro hcoord
    have hleft : x 0 := by
      exact (hcoord 0 (by omega)).mpr (by simp [forwardDeletionWitness])
    have hright : ¬ x (n - 1) := by
      intro hx
      have hw := (hcoord (n - 1) (by omega)).mp hx
      simp only [forwardDeletionWitness] at hw
      omega
    have hedge : ∀ j, j + 1 < n → j ≠ i → x j → x (j + 1) := by
      intro j hj hji hx
      have hwj := (hcoord j (by omega)).mp hx
      have hwnext := forward_witness_other_forward i j hji hwj
      exact (hcoord (j + 1) hj).mpr hwnext
    have hxi : x i := by
      exact (hcoord i (by omega)).mpr (by simp [forwardDeletionWitness])
    have hnxi : ¬ x (i + 1) := by
      intro hx
      have hw := (hcoord (i + 1) hi).mp hx
      simp only [forwardDeletionWitness] at hw
      omega
    exact ⟨hleft, hright, hedge, hxi, hnxi⟩

#print axioms SelectorPartial.forward_core_selector_singleton

theorem deleted_left_core_unique (n : Nat) (hn : 1 ≤ n)
    (x : Nat → Prop) (hright : ¬ x (n - 1))
    (hedge : ∀ j, j + 1 < n → x j → x (j + 1)) :
    ∀ j, j < n → ¬ x j := by
  have hchain (j : Nat) (hjn : j < n) :
      ∀ t, j ≤ t → t < n → x j → x t := by
    intro t hjt htn
    induction t with
    | zero =>
        have : j = 0 := by omega
        subst j
        intro hx
        exact hx
    | succ t ih =>
        by_cases hEq : j = t + 1
        · subst j
          intro hx
          exact hx
        · have hjt' : j ≤ t := by omega
          intro hx
          have hxt : x t := ih hjt' (by omega) hx
          exact hedge t (by omega) hxt
  intro j hjn hx
  have hend : x (n - 1) :=
    hchain j hjn (n - 1) (by omega) (by omega) hx
  exact hright hend


theorem deleted_right_core_unique (n : Nat) (_hn : 1 ≤ n)
    (x : Nat → Prop) (hleft : x 0)
    (hedge : ∀ j, j + 1 < n → x j → x (j + 1)) :
    ∀ j, j < n → x j := by
  intro j hjn
  induction j with
  | zero => simpa using hleft
  | succ j ih =>
      exact hedge j (by omega) (ih (by omega))

#print axioms SelectorPartial.deleted_left_core_unique
#print axioms SelectorPartial.deleted_right_core_unique

theorem left_unit_core_selector_singleton (n : Nat) (hn : 1 ≤ n)
    (x : Nat → Prop) :
    leftUnitCoreSelector n x ↔ ∀ j, j < n → ¬ x j := by
  constructor
  · intro hs
    rcases hs with ⟨_, hright, hedge⟩
    exact deleted_left_core_unique n hn x hright hedge
  · intro hall
    refine ⟨hall 0 (by omega), hall (n - 1) (by omega), ?_⟩
    intro j hj hx
    exact False.elim ((hall j (by omega)) hx)


theorem right_unit_core_selector_singleton (n : Nat) (hn : 1 ≤ n)
    (x : Nat → Prop) :
    rightUnitCoreSelector n x ↔ ∀ j, j < n → x j := by
  constructor
  · intro hs
    rcases hs with ⟨hleft, _, hedge⟩
    exact deleted_right_core_unique n hn x hleft hedge
  · intro hall
    refine ⟨hall 0 (by omega), hall (n - 1) (by omega), ?_⟩
    intro j hj hx
    exact hall (j + 1) hj

#print axioms SelectorPartial.left_unit_core_selector_singleton
#print axioms SelectorPartial.right_unit_core_selector_singleton


theorem false_witness_fails_left_unit :
    ¬ falseWitness 0 := by
  simp [falseWitness]

theorem true_witness_fails_right_unit (n : Nat) :
    trueWitness (n - 1) := by
  simp [trueWitness]

theorem false_witness_forward (j : Nat) :
    falseWitness j → falseWitness (j + 1) := by
  simp [falseWitness]

theorem false_witness_reverse (j : Nat) :
    falseWitness (j + 1) → falseWitness j := by
  simp [falseWitness]

theorem true_witness_forward (j : Nat) :
    trueWitness j → trueWitness (j + 1) := by
  simp [trueWitness]

theorem true_witness_reverse (j : Nat) :
    trueWitness (j + 1) → trueWitness j := by
  simp [trueWitness]

#print axioms SelectorPartial.forward_witness_other_forward
#print axioms SelectorPartial.forward_witness_all_reverse
#print axioms SelectorPartial.degree_one_ips_identity
#print axioms SelectorPartial.adjacent_violation_sum
#print axioms SelectorPartial.sum_adjacent
#print axioms SelectorPartial.degree_one_ips_identity


theorem pointFactor_eq (w x : Bool) :
    pointFactor w x = if w = x then 1 else 0 := by
  cases w <;> cases x <;>
    simp [pointFactor, boolAsF₂, ZModModule.add_self]

theorem singleton_product_eval {n : Nat} (w x : Fin n → Bool) :
    singletonProductEval w x = if x = w then 1 else 0 := by
  classical
  by_cases h : x = w
  · subst x
    simp [singletonProductEval, pointFactor_eq]
  · have hdiff : ∃ i : Fin n, x i ≠ w i := by
      by_contra hno
      apply h
      funext i
      by_contra hne
      exact hno ⟨i, hne⟩
    obtain ⟨i, hi⟩ := hdiff
    have hzero : pointFactor (w i) (x i) = 0 := by
      rw [pointFactor_eq]
      simp [Ne.symm hi]
    rw [singletonProductEval, Finset.prod_eq_zero (Finset.mem_univ i) hzero]
    simp [h]

#print axioms SelectorPartial.pointFactor_eq
#print axioms SelectorPartial.singleton_product_eval

end SelectorPartial

noncomputable section

namespace SelectorClauseOrder


end SelectorClauseOrder

end

noncomputable section

namespace SelectorClauseOrder

open SelectorPartial
theorem clause_card (n : Nat) (hn : 2 ≤ n) :
    Fintype.card (Clause n) = 2 * n := by
  simp [Clause, Fintype.card_sum, Fintype.card_fin]
  omega

open SelectorPartial



theorem agreesOn_iff_deletionBit {n : Nat} (d : Clause n)
    (hd : isCore d) (x : Nat → Prop) :
    agreesOn x d ↔ ∀ j, j < n → (x j ↔ deletionBit d j = true) := by
  cases d with
  | inl _ => simp [agreesOn, deletionPoint, deletionBit]
  | inr c =>
      cases c with
      | inl _ => simp [agreesOn, deletionPoint, deletionBit]
      | inr c =>
          cases c with
          | inl i => simp [agreesOn, deletionPoint, deletionBit, decide_eq_true_eq]
          | inr i => simp [isCore] at hd

theorem orderedClause_injective {n : Nat} (hn : 2 ≤ n)
    (π : Equiv.Perm (Fin (2 * n))) :
    Function.Injective (orderedClause hn π) := by
  intro p q h
  exact π.injective ((clauseEquivFin n hn).injective h)

theorem coreSelector_bridge {n : Nat} (hn : 2 ≤ n)
    (π : Equiv.Perm (Fin (2 * n))) (p : Fin (2 * n))
    (hp : corePosition hn π p)
    (hmax : ∀ q, corePosition hn π q → q ≤ p)
    (x : Nat → Prop) :
    SelectorOrder.coreSelectorAt (corePosition hn π) (passAt hn π) p x ↔
      coreCondition (orderedClause hn π p) x := by
  classical
  constructor
  · rintro ⟨hp, hfail, hbefore⟩
    refine ⟨hfail, ?_⟩
    intro c hc hne
    let q := π.symm ((clauseEquivFin n hn).symm c)
    have hqcl : orderedClause hn π q = c := by
      simp [orderedClause, q]
    have hqcore : corePosition hn π q := by
      simpa [corePosition, hqcl] using hc
    have hqne : q ≠ p := by
      intro he
      apply hne
      calc
        c = orderedClause hn π q := hqcl.symm
        _ = orderedClause hn π p := congrArg (orderedClause hn π) he
        _ = orderedClause hn π p := rfl
    have hqp : q < p := lt_of_le_of_ne (hmax q hqcore) hqne
    simpa [passAt, hqcl] using hbefore q hqcore hqp
  · rintro ⟨hfail, hother⟩
    refine ⟨hp, hfail, ?_⟩
    · intro q hq hqp
      let c := orderedClause hn π q
      have hcne : c ≠ orderedClause hn π p := by
        intro he
        have hEq : q = p := orderedClause_injective hn π he
        exact (ne_of_lt hqp) hEq
      exact hother c (by simpa [c, corePosition] using hq) hcne


theorem deletionPoint_passes_reverse {n : Nat} (hn : 2 ≤ n)
    (d : Clause n) (hd : isCore d) (x : Nat → Prop)
    (ha : agreesOn x d) (i : Fin (n - 1)) :
    passClause x (reverse i) := by
  cases d with
  | inl _ =>
      intro hx
      exact False.elim ((ha (i.val + 1) (by omega)).mp hx)
  | inr c =>
      cases c with
      | inl _ =>
          intro hx
          exact (ha i.val (by omega)).mpr True.intro
      | inr c =>
          cases c with
          | inl j =>
              intro hx
              have hnext := (ha (i.val + 1) (by omega)).mp hx
              have hle : i.val + 1 ≤ j.val := by
                simpa [deletionPoint, forward] using hnext
              have hle' : i.val ≤ j.val := by omega
              exact (ha i.val (by omega)).mpr (by
                simpa [deletionPoint, forward] using hle')
          | inr j => simp [isCore, reverse] at hd



theorem coreCondition_singleton {n : Nat} (hn : 2 ≤ n)
    (d : Clause n) (hd : isCore d) (x : Nat → Prop) :
    coreCondition d x ↔ agreesOn x d := by
  classical
  cases d with
  | inl u =>
      constructor
      · rintro ⟨hfail, hpass⟩
        have hright : ¬ x (n - 1) :=
          hpass rightUnit (by simp [isCore, rightUnit]) (by simp [leftUnit, rightUnit])
        have hforward : ∀ j, j + 1 < n → x j → x (j + 1) := by
          intro j hj hx
          let i : Fin (n - 1) := ⟨j, by omega⟩
          exact hpass (forward i) (by simp [isCore, forward])
            (by simp [leftUnit, forward])
            hx
        have hall := (left_unit_core_selector_singleton n (by omega) x).mp
          ⟨hfail, hright, hforward⟩
        intro j hj
        change x j ↔ False
        exact ⟨hall j hj, fun hfalse => False.elim hfalse⟩
      · intro hall
        refine ⟨?_, ?_⟩
        · intro hx
          exact (hall 0 (by omega)).mp hx
        · intro c hc hne
          cases c with
          | inl _ => exact False.elim (hne rfl)
          | inr c =>
              cases c with
              | inl _ =>
                  intro hx
                  exact (hall (n - 1) (by omega)).mp hx
              | inr c =>
                  cases c with
                  | inl i =>
                      intro hx
                      exact False.elim ((hall i.val (by omega)).mp hx)
                  | inr i => simp [isCore] at hc
  | inr c =>
      cases c with
      | inl u =>
          constructor
          · rintro ⟨hfail, hpass⟩
            have hleft : x 0 :=
              hpass leftUnit (by simp [isCore, leftUnit]) (by simp [leftUnit, rightUnit])
            have hforward : ∀ j, j + 1 < n → x j → x (j + 1) := by
              intro j hj hx
              let i : Fin (n - 1) := ⟨j, by omega⟩
              exact hpass (forward i) (by simp [isCore, forward])
                (by simp [rightUnit, forward])
                hx
            have htrue := (right_unit_core_selector_singleton n (by omega) x).mp
              ⟨hleft, by
                by_contra hlast
                exact hfail hlast, hforward⟩
            intro j hj
            change x j ↔ True
            exact ⟨fun _ => True.intro, fun _ => htrue j hj⟩
          · intro hall
            refine ⟨?_, ?_⟩
            · intro hlast
              exact hlast ((hall (n - 1) (by omega)).mpr True.intro)
            · intro c hc hne
              cases c with
              | inl _ =>
                  exact (hall 0 (by omega)).mpr True.intro
              | inr c =>
                  cases c with
                  | inl _ => exact False.elim (hne rfl)
                  | inr c =>
                      cases c with
                      | inl i =>
                          intro hx
                          exact (hall (i.val + 1) (by omega)).mpr True.intro
                      | inr i => simp [isCore] at hc
      | inr c =>
          cases c with
          | inl i =>
              constructor
              · rintro ⟨hfail, hpass⟩
                have hleft : x 0 :=
                  hpass leftUnit (by simp [isCore, leftUnit])
                    (by simp [forward, leftUnit])
                have hright : ¬ x (n - 1) :=
                  hpass rightUnit (by simp [isCore, rightUnit])
                    (by simp [forward, rightUnit])
                have hedge : ∀ j, j + 1 < n → j ≠ i.val → x j → x (j + 1) := by
                  intro j hj hji hx
                  let k : Fin (n - 1) := ⟨j, by omega⟩
                  have hne : forward k ≠ forward i := by
                    intro he
                    apply hji
                    exact congrArg Fin.val (by simpa [forward] using he)
                  exact hpass (forward k) (by simp [isCore, forward]) hne hx
                have hbad : x i.val ∧ ¬ x (i.val + 1) := _root_.not_imp.mp hfail
                have hcoord := (forward_core_selector_singleton n i.val
                  (by omega) x).mp ⟨hleft, hright, hedge, hbad.1, hbad.2⟩
                intro j hj
                change x j ↔ j ≤ i.val
                exact hcoord j hj
              · intro hall
                have hleft : x 0 := (hall 0 (by omega)).mpr (by simp [deletionPoint, forward])
                have hright : ¬ x (n - 1) := by
                  intro hx
                  have hprefix := (hall (n - 1) (by omega)).mp hx
                  simp [deletionPoint] at hprefix
                  omega
                refine ⟨?_, ?_⟩
                · intro hgood
                  have hxi := (hall i.val (by omega)).mpr (by simp [deletionPoint])
                  have hnext := (hall (i.val + 1) (by omega)).mp (hgood hxi)
                  simp [deletionPoint] at hnext
                · intro c hc hne
                  cases c with
                  | inl _ => simpa [passClause] using hleft
                  | inr c =>
                      cases c with
                      | inl _ => exact hright
                      | inr c =>
                          cases c with
                          | inl j =>
                              have hji : j.val ≠ i.val := by
                                intro heq
                                apply hne
                                simpa [forward] using Fin.ext heq
                              intro hx
                              have hpre := (hall j.val (by omega)).mp hx
                              have hstep := forward_witness_other_forward i.val j.val hji hpre
                              exact (hall (j.val + 1) (by omega)).mpr hstep
                          | inr j => simp [isCore, reverse] at hc
          | inr i => simp [isCore] at hd




theorem first_failure_last_core_agreesOn {n : Nat} (hn : 2 ≤ n)
    (π : Equiv.Perm (Fin (2 * n))) :
    ∃ p : Fin (2 * n), corePosition hn π p ∧
      (∀ q, corePosition hn π q → q ≤ p) ∧
      ∀ x, SelectorOrder.firstFailureAt (passAt hn π) p x ↔
        agreesOn x (orderedClause hn π p) := by
  classical
  let core : Fin (2 * n) → Prop := corePosition hn π
  have hne : ∃ p, core p := by
    let p := π.symm ((clauseEquivFin n hn).symm leftUnit)
    refine ⟨p, ?_⟩
    simp [core, corePosition, p, orderedClause, leftUnit, isCore]
  obtain ⟨p, hp, hmax⟩ := SelectorOrder.exists_last_core_position core hne
  refine ⟨p, hp, hmax, ?_⟩
  intro x
  rw [SelectorOrder.first_failure_at_last_core_iff core (passAt hn π) p x hp hmax]
  constructor
  · rintro ⟨hselector, _⟩
    exact (coreCondition_singleton hn (orderedClause hn π p) hp x).mp
      ((coreSelector_bridge hn π p hp hmax x).mp hselector)
  · intro ha
    refine ⟨(coreSelector_bridge hn π p hp hmax x).mpr
      ((coreCondition_singleton hn (orderedClause hn π p) hp x).mpr ha), ?_⟩
    intro q hqp hnot
    have hnot' : ¬ isCore (orderedClause hn π q) := by
      simpa [core, corePosition] using hnot
    change passClause x (orderedClause hn π q)
    cases hcl : orderedClause hn π q with
    | inl _ => simp [hcl, isCore] at hnot'
    | inr c =>
        cases c with
        | inl _ => simp [hcl, isCore] at hnot'
        | inr c =>
            cases c with
            | inl _ => simp [hcl, isCore] at hnot'
            | inr i =>
                exact deletionPoint_passes_reverse hn (orderedClause hn π p) hp x ha i

#print axioms first_failure_last_core_agreesOn

end SelectorClauseOrder

end

noncomputable section

namespace SelectorPolynomial

theorem adjacent_violation_poly (a b : Poly) :
    forwardViolation a b + reverseViolation a b = a + b := by
  rw [forwardViolation, reverseViolation]
  simp only [sub_eq_add_neg, ZModModule.neg_eq_self, mul_add, mul_one]
  rw [mul_comm b a]
  calc
    a + a * b + (b + a * b) = a + (b + (a * b + a * b)) := by
      rw [add_assoc]
      congr 1
      rw [← add_assoc, add_comm (a * b) b, add_assoc]
    _ = a + b := by rw [ZModModule.add_self, add_zero]


#print axioms SelectorPolynomial.adjacent_violation_poly
end SelectorPolynomial

end

noncomputable section

namespace SelectorPolynomial

theorem pointFactor_eq (w x : Bool) :
    pointFactor w x = if w = x then 1 else 0 := by
  cases w <;> cases x <;> simp [pointFactor, boolAsF₂]
  rw [ZModModule.add_self]



theorem pointProduct_eq_singleton (n : Nat) (w x : Nat → Bool) :
    (∏ i ∈ Finset.range n, pointFactor (w i) (x i)) =
      if ∀ i, i < n → w i = x i then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.prod_range_succ, pointFactor_eq, ih]
      have hsplit :
          (∀ i, i < n + 1 → w i = x i) ↔
            (∀ i, i < n → w i = x i) ∧ w n = x n := by
        constructor
        · intro hall
          exact ⟨fun i hi => hall i (by omega), hall n (by omega)⟩
        · rintro ⟨hpre, hlast⟩ i hi
          by_cases hlt : i < n
          · exact hpre i hlt
          · have : i = n := by omega
            subst i
            exact hlast
      by_cases hpre : ∀ i, i < n → w i = x i
      · by_cases hlast : w n = x n
        · have hallRange : ∀ i, i < n + 1 → w i = x i := by
            intro i hi
            by_cases hlt : i < n
            · exact hpre i hlt
            · have : i = n := by omega
              subst i
              exact hlast
          simp only [if_pos hpre, if_pos hlast, if_pos hallRange, one_mul]
        · have hnallRange : ¬ (∀ i, i < n + 1 → w i = x i) := by
            intro h
            exact hlast (h n (by omega))
          simp only [if_pos hpre, if_neg hlast, if_neg hnallRange, one_mul, zero_mul]
      · have hnallRange : ¬ (∀ i, i < n + 1 → w i = x i) := by
          intro h
          apply hpre
          intro i hi
          exact h i (by omega)
        simp only [if_neg hpre, if_neg hnallRange, zero_mul]

theorem eval_pointPolynomial (n : Nat) (w x : Nat → Bool) :
    MvPolynomial.eval (fun i => boolAsF₂ (x i)) (pointPolynomial n w) =
      ∏ i ∈ Finset.range n, pointFactor (w i) (x i) := by
  induction n with
  | zero => simp [pointPolynomial]
  | succ n ih =>
      have hprod : pointPolynomial (n + 1) w = pointPolynomial n w *
          (if w n then MvPolynomial.X n else 1 + MvPolynomial.X n) := by
        simp [pointPolynomial, Finset.prod_range_succ]
      rw [hprod, map_mul, ih, Finset.prod_range_succ]
      cases hw : w n <;> cases hx : x n <;>
        norm_num [pointFactor, boolAsF₂, hw, hx]


theorem eval_pointPolynomial_singleton (n : Nat) (w x : Nat → Bool) :
    MvPolynomial.eval (fun i => boolAsF₂ (x i)) (pointPolynomial n w) =
      if ∀ i, i < n → w i = x i then 1 else 0 := by
  rw [eval_pointPolynomial, pointProduct_eq_singleton]
theorem eval_pointPolynomial_eq_one_iff (n : Nat) (w x : Nat → Bool) :
    MvPolynomial.eval (fun i => boolAsF₂ (x i)) (pointPolynomial n w) = 1 ↔
      ∀ i, i < n → w i = x i := by
  rw [eval_pointPolynomial_singleton]
  by_cases h : ∀ i, i < n → w i = x i <;> simp [h]

theorem eval_pointPolynomial_eq_zero_iff (n : Nat) (w x : Nat → Bool) :
    MvPolynomial.eval (fun i => boolAsF₂ (x i)) (pointPolynomial n w) = 0 ↔
      ¬ ∀ i, i < n → w i = x i := by
  rw [eval_pointPolynomial_singleton]
  by_cases h : ∀ i, i < n → w i = x i <;> simp [h]

#print axioms pointFactor_eq
#print axioms eval_pointPolynomial
#print axioms pointProduct_eq_singleton
#print axioms eval_pointPolynomial_singleton
#print axioms eval_pointPolynomial_eq_one_iff
#print axioms eval_pointPolynomial_eq_zero_iff

end SelectorPolynomial

end

noncomputable section

namespace SelectorPolynomial


theorem fullExponent_succ (n : Nat) :
    fullExponent (n + 1) = fullExponent n + Finsupp.single n 1 := by
  simp [fullExponent, Finset.sum_range_succ]

theorem fullExponent_apply (n i : Nat) :
    fullExponent n i = if i < n then 1 else 0 := by
  simp [fullExponent, Finsupp.sum_apply, Finsupp.single_apply]

end SelectorPolynomial

end

noncomputable section

namespace SelectorPolynomial



theorem independentOf_mul (p q : Poly) (i : Nat)
    (hp : independentOf p i) (hq : independentOf q i) :
    independentOf (p * q) i := by
  classical
  intro e he
  have hmem := MvPolynomial.support_mul p q he
  rcases Finset.mem_add.mp hmem with ⟨a, ha, b, hb, hab⟩
  rw [← hab]
  simp [hp a ha, hq b hb]

theorem factor_independent_of_gt (i k : Nat) (w : Nat → Bool)
    (hik : i < k) :
    independentOf (if w i then MvPolynomial.X i else 1 + MvPolynomial.X i : Poly) k := by
  classical
  intro e he
  have hcoeff : MvPolynomial.coeff e
      (if w i then MvPolynomial.X i else 1 + MvPolynomial.X i : Poly) ≠ 0 :=
    MvPolynomial.mem_support_iff.mp he
  by_cases hzero : e = 0
  · simp [hzero]
  · by_cases hsingle : e = Finsupp.single i 1
    · subst e
      simp [ne_of_gt hik]
    · by_cases hbit : w i
      · simp [hbit, MvPolynomial.coeff_X, hsingle, eq_comm] at hcoeff
      · simp [hbit, MvPolynomial.coeff_add, MvPolynomial.coeff_one,
          MvPolynomial.coeff_X, hzero, hsingle, eq_comm] at hcoeff

theorem pointPolynomial_independent (n : Nat) (w : Nat → Bool) (k : Nat)
    (hkn : n ≤ k) :
    independentOf (pointPolynomial n w) k := by
  classical
  induction n with
  | zero =>
      intro e he
      have heq : e = 0 := by simpa [pointPolynomial] using he
      subst e
      rfl
  | succ n ih =>
      rw [pointPolynomial, Finset.prod_range_succ]
      apply independentOf_mul
      · exact ih (by omega)
      · exact factor_independent_of_gt n k w (by omega)

#print axioms SelectorPolynomial.pointPolynomial_independent

end SelectorPolynomial

end

noncomputable section

namespace SelectorPolynomial

theorem coeff_pointPolynomial_full (n : Nat) (w : Nat → Bool) :
    MvPolynomial.coeff (fullExponent n) (pointPolynomial n w) = 1 := by
  classical
  induction n with
  | zero =>
      simp [pointPolynomial, fullExponent, MvPolynomial.coeff_one]
  | succ n ih =>
      have hprod : pointPolynomial (n + 1) w =
          pointPolynomial n w *
            (if w n then MvPolynomial.X n else 1 + MvPolynomial.X n) := by
        simp [pointPolynomial, Finset.prod_range_succ]
      rw [hprod, fullExponent_succ]
      by_cases hbit : w n
      · rw [if_pos hbit, MvPolynomial.coeff_mul_X]
        exact ih
      · rw [if_neg hbit, mul_add, mul_one, MvPolynomial.coeff_add]
        have hzero : MvPolynomial.coeff
            (fullExponent n + Finsupp.single n 1) (pointPolynomial n w) = 0 := by
          apply MvPolynomial.notMem_support_iff.mp
          intro hmem
          have hcoord := pointPolynomial_independent n w n (by omega)
            (fullExponent n + Finsupp.single n 1) hmem
          have hvalue :
              (fullExponent n + (Finsupp.single n (1 : Nat) : Nat →₀ Nat)) n = 1 := by
            simp only [Finsupp.add_apply, fullExponent_apply]
            simp
          rw [hvalue] at hcoord
          norm_num at hcoord
        rw [hzero, MvPolynomial.coeff_mul_X]
        simpa using ih

#print axioms SelectorPolynomial.coeff_pointPolynomial_full

end SelectorPolynomial

end

noncomputable section

namespace SelectorPolynomial

theorem fullExponent_total (n : Nat) :
    (fullExponent n).sum (fun _ e => e) = n := by
  induction n with
  | zero => simp [fullExponent]
  | succ n ih =>
      rw [fullExponent_succ]
      simp [Finsupp.sum_add_index', ih]

theorem pointPolynomial_totalDegree (n : Nat) (w : Nat → Bool) :
    MvPolynomial.totalDegree (pointPolynomial n w) = n := by
  have hupper : MvPolynomial.totalDegree (pointPolynomial n w) ≤ n := by
    calc
      MvPolynomial.totalDegree (pointPolynomial n w) ≤
          ∑ i ∈ Finset.range n,
            MvPolynomial.totalDegree
              (if w i then MvPolynomial.X i else 1 + MvPolynomial.X i : Poly) := by
        exact MvPolynomial.totalDegree_finsetProd _ _
      _ ≤ ∑ _i ∈ Finset.range n, 1 := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases hbit : w i
        · simp [hbit]
        · have hterm : MvPolynomial.totalDegree
              (1 + MvPolynomial.X i : Poly) ≤ 1 := by
            calc
              MvPolynomial.totalDegree (1 + MvPolynomial.X i) ≤
                  max (MvPolynomial.totalDegree (1 : Poly))
                    (MvPolynomial.totalDegree (MvPolynomial.X i)) :=
                MvPolynomial.totalDegree_add _ _
              _ ≤ 1 := by simp
          simpa [hbit] using hterm
      _ = n := by simp
  have hmem : fullExponent n ∈ (pointPolynomial n w).support :=
    MvPolynomial.mem_support_iff.mpr <| by
      rw [coeff_pointPolynomial_full]
      exact one_ne_zero
  have hlower : n ≤ MvPolynomial.totalDegree (pointPolynomial n w) := by
    calc
      n = (fullExponent n).sum (fun _ e => e) := (fullExponent_total n).symm
      _ ≤ MvPolynomial.totalDegree (pointPolynomial n w) :=
        MvPolynomial.le_totalDegree hmem
  exact Nat.le_antisymm hupper hlower

#print axioms SelectorPolynomial.pointPolynomial_totalDegree

end SelectorPolynomial

end

noncomputable section

namespace SelectorClauseOrder




theorem all_orders_selector_degree {n : Nat} (hn : 2 ≤ n)
    (π : Equiv.Perm (Fin (2 * n))) :
    ∃ p : Fin (2 * n), corePosition hn π p ∧
      (∀ q, corePosition hn π q → q ≤ p) ∧
      (∀ x, SelectorOrder.firstFailureAt (passAt hn π) p x ↔
        ∀ j, j < n → (x j ↔ deletionBit (orderedClause hn π p) j = true)) ∧
      MvPolynomial.totalDegree
        (SelectorPolynomial.pointPolynomial n (deletionBit (orderedClause hn π p))) = n := by
  obtain ⟨p, hp, hmax, hselector⟩ := first_failure_last_core_agreesOn hn π
  refine ⟨p, hp, hmax, ?_, ?_⟩
  · intro x
    rw [hselector x, agreesOn_iff_deletionBit (orderedClause hn π p) hp x]
  · exact SelectorPolynomial.pointPolynomial_totalDegree n
      (deletionBit (orderedClause hn π p))

#print axioms all_orders_selector_degree

end SelectorClauseOrder

end

noncomputable section

namespace SelectorClauseOrder

theorem agreesOn_bool_iff_deletionBits {n : Nat} (d : Clause n)
    (hd : isCore d) (x : Nat → Bool) :
    agreesOn (fun j => x j = true) d ↔
      ∀ j, j < n → x j = deletionBit d j := by
  rw [agreesOn_iff_deletionBit d hd]
  constructor
  · intro h j hj
    have hiff := h j hj
    cases hx : x j <;> cases hw : deletionBit d j <;> simp_all
  · intro h j hj
    rw [h j hj]

theorem first_failure_pointPolynomial_eval {n : Nat} (hn : 2 ≤ n)
    (π : Equiv.Perm (Fin (2 * n))) :
    ∃ p : Fin (2 * n), corePosition hn π p ∧
      (∀ q, corePosition hn π q → q ≤ p) ∧
      ∀ x : Nat → Bool,
        (SelectorOrder.firstFailureAt (passAt hn π) p (fun j => x j = true) ↔
          MvPolynomial.eval (fun j => SelectorPolynomial.boolAsF₂ (x j))
            (SelectorPolynomial.pointPolynomial n (deletionBit (orderedClause hn π p))) = 1) ∧
        (¬ SelectorOrder.firstFailureAt (passAt hn π) p (fun j => x j = true) ↔
          MvPolynomial.eval (fun j => SelectorPolynomial.boolAsF₂ (x j))
            (SelectorPolynomial.pointPolynomial n (deletionBit (orderedClause hn π p))) = 0) := by
  obtain ⟨p, hp, hmax, hselector⟩ := first_failure_last_core_agreesOn hn π
  refine ⟨p, hp, hmax, ?_⟩
  intro x
  have hbits :
      SelectorOrder.firstFailureAt (passAt hn π) p (fun j => x j = true) ↔
        ∀ j, j < n → x j = deletionBit (orderedClause hn π p) j := by
    calc
      _ ↔ agreesOn (fun j => x j = true) (orderedClause hn π p) := hselector _
      _ ↔ ∀ j, j < n → x j = deletionBit (orderedClause hn π p) j :=
        agreesOn_bool_iff_deletionBits (orderedClause hn π p) hp x
  constructor
  · rw [hbits]
    simpa only [eq_comm] using (SelectorPolynomial.eval_pointPolynomial_eq_one_iff n
      (deletionBit (orderedClause hn π p)) x).symm
  · rw [not_congr hbits]
    simpa only [eq_comm] using (SelectorPolynomial.eval_pointPolynomial_eq_zero_iff n
      (deletionBit (orderedClause hn π p)) x).symm

#print axioms agreesOn_bool_iff_deletionBits
#print axioms first_failure_pointPolynomial_eval

end SelectorClauseOrder

end

noncomputable section

namespace SelectorPolynomial

theorem boolMonomial_sum_zero {n : Nat} (e : Fin n →₀ Nat)
    (hdeg : (e.sum fun _ a => a) < n) :
    (∑ (x : Fin n → Bool), ∏ (i : Fin n), boolAsF₂Sum (x i) ^ e i) = 0 := by
  classical
  have hfactor :
      (∑ (x : Fin n → Bool), ∏ (i : Fin n), boolAsF₂Sum (x i) ^ e i) =
        ∏ (i : Fin n), ∑ (b : Bool), boolAsF₂Sum b ^ e i := by
    rw [← Fintype.piFinset_univ]
    exact Finset.sum_prod_piFinset Finset.univ
      (fun i b => boolAsF₂Sum b ^ e i)
  rw [hfactor]
  have hnotfull : ∃ i : Fin n, e i = 0 := by
    by_contra h
    have hpos : ∀ i : Fin n, 1 ≤ e i := by
      intro i
      have hi : e i ≠ 0 := by
        intro hz
        apply h
        exact ⟨i, hz⟩
      omega
    have hsum : e.sum (fun _ a => a) = ∑ (i : Fin n), e i :=
      Finsupp.sum_fintype e (fun _ a => a) (by intro i; simp)
    have hge : n ≤ e.sum (fun _ a => a) := by
      rw [hsum]
      calc
        n = ∑ (_i : Fin n), 1 := by simp
        _ ≤ ∑ (i : Fin n), e i := Finset.sum_le_sum fun i _ => hpos i
    omega
  obtain ⟨i, hi⟩ := hnotfull
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [hi, Fintype.sum_bool]
  simp only [boolAsF₂Sum, ↓reduceIte, pow_zero]
  exact ZModModule.add_self 1

#print axioms boolMonomial_sum_zero

end SelectorPolynomial

end

noncomputable section

namespace SelectorPolynomial

theorem sum_eval_zero_of_supported_degrees_lt {n : Nat}
    (p : MvPolynomial (Fin n) F₂)
    (hdeg : ∀ e, e ∈ p.support → (e.sum fun _ a => a) < n) :
    (∑ (x : Fin n → Bool),
      MvPolynomial.eval (fun i => boolAsF₂Sum (x i)) p) = 0 := by
  classical
  rw [show (∑ (x : Fin n → Bool),
        MvPolynomial.eval (fun i => boolAsF₂Sum (x i)) p) =
      ∑ (x : Fin n → Bool),
        ∑ e ∈ p.support,
          MvPolynomial.coeff e p * ∏ i : Fin n, boolAsF₂Sum (x i) ^ e i by
      apply Finset.sum_congr rfl
      intro x hx
      exact MvPolynomial.eval_eq' _ _]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e he
  rw [← Finset.mul_sum]
  rw [boolMonomial_sum_zero e (hdeg e he), mul_zero]

#print axioms sum_eval_zero_of_supported_degrees_lt

end SelectorPolynomial

end

noncomputable section

namespace SelectorPolynomial




theorem totalDegree_ge_n_of_singleton_eval (n : Nat) (w : Fin n → Bool)
    (p : MvPolynomial (Fin n) F₂)
    (hpoint : ∀ x : Fin n → Bool,
      MvPolynomial.eval (fun i => boolAsF₂Sum (x i)) p = if x = w then 1 else 0) :
    n ≤ MvPolynomial.totalDegree p := by
  classical
  by_contra hnot
  have hdeg : MvPolynomial.totalDegree p < n := by omega
  have hzero :
      (∑ (x : Fin n → Bool),
        MvPolynomial.eval (fun i => boolAsF₂Sum (x i)) p) = 0 := by
    apply sum_eval_zero_of_supported_degrees_lt
    intro e he
    have hle := MvPolynomial.le_totalDegree he
    omega
  have hone :
      (∑ (x : Fin n → Bool),
        MvPolynomial.eval (fun i => boolAsF₂Sum (x i)) p) = 1 := by
    have hfun :
        (fun x : Fin n → Bool => MvPolynomial.eval (fun i => boolAsF₂Sum (x i)) p) =
          (fun x => if x = w then (1 : F₂) else 0) := by
      funext x
      exact hpoint x
    rw [hfun]
    change (∑ x ∈ (Finset.univ : Finset (Fin n → Bool)),
      if x = w then (1 : F₂) else 0) = 1
    rw [Finset.sum_ite_eq']
    simp
  rw [hzero] at hone
  exact zero_ne_one hone

#print axioms totalDegree_ge_n_of_singleton_eval

end SelectorPolynomial

end

noncomputable section

namespace SelectorPolynomial


theorem sum_adjacent_polynomials (f : Nat → Poly) (k : Nat) :
    (∑ i ∈ Finset.range k, (f i + f (i + 1))) = f 0 + f k := by
  induction k with
  | zero =>
      simpa using (ZModModule.add_self (f 0)).symm
  | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      calc
        f 0 + f k + (f k + f (k + 1)) =
            f 0 + (f k + f k) + f (k + 1) := by ac_rfl
        _ = f 0 + f (k + 1) := by
          rw [ZModModule.add_self]
          simp



theorem degree_one_ips_identity_poly (n : Nat) (hn : 2 ≤ n) :
    (∑ i ∈ Finset.range (n - 1),
      (forwardViolation (MvPolynomial.X i) (MvPolynomial.X (i + 1)) +
       reverseViolation (MvPolynomial.X i) (MvPolynomial.X (i + 1)))) +
      (1 - MvPolynomial.X 0) + MvPolynomial.X (n - 1) = 1 := by
  have hsum : (∑ i ∈ Finset.range (n - 1),
      ((MvPolynomial.X i : Poly) + MvPolynomial.X (i + 1))) =
      (MvPolynomial.X 0 : Poly) + MvPolynomial.X (n - 1) := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using
      sum_adjacent_polynomials (fun i : Nat => (MvPolynomial.X i : Poly)) (n - 1)
  have hedges :
      (∑ i ∈ Finset.range (n - 1),
        (forwardViolation (MvPolynomial.X i) (MvPolynomial.X (i + 1)) +
         reverseViolation (MvPolynomial.X i) (MvPolynomial.X (i + 1)))) =
      ∑ i ∈ Finset.range (n - 1),
        ((MvPolynomial.X i : Poly) + MvPolynomial.X (i + 1)) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact adjacent_violation_poly _ _
  rw [hedges, hsum]
  simp only [sub_eq_add_neg, ZModModule.neg_eq_self]
  calc
    MvPolynomial.X 0 + MvPolynomial.X (n - 1) +
        (1 + MvPolynomial.X 0) + MvPolynomial.X (n - 1) =
      (MvPolynomial.X 0 + MvPolynomial.X 0) +
        (MvPolynomial.X (n - 1) + MvPolynomial.X (n - 1)) + 1 := by ac_rfl
    _ = 1 := by
      rw [ZModModule.add_self, zero_add, ZModModule.add_self]
      simp

#print axioms degree_one_ips_identity_poly

end SelectorPolynomial

end
open P06SelectorObstruction

theorem solution {n : Nat} (hn : 2 ≤ n)
    (π : Equiv.Perm (Fin (2 * n))) :
    ∃ p : Fin (2 * n), P06SelectorObstruction.corePosition hn π p ∧
      (∀ q, P06SelectorObstruction.corePosition hn π q → q ≤ p) ∧
      (∀ x : Nat → Bool,
        (P06SelectorObstruction.firstFailure hn π p x ↔
          MvPolynomial.eval (fun j => SelectorPolynomial.boolAsF₂ (x j))
            (P06SelectorObstruction.selectorPolynomial hn π p) = 1) ∧
        (¬ P06SelectorObstruction.firstFailure hn π p x ↔
          MvPolynomial.eval (fun j => SelectorPolynomial.boolAsF₂ (x j))
            (P06SelectorObstruction.selectorPolynomial hn π p) = 0)) ∧
      MvPolynomial.totalDegree (P06SelectorObstruction.selectorPolynomial hn π p) = n ∧
      P06SelectorObstruction.nativeCombination n = 1 ∧
      (∀ (m : Nat) (w : Fin m → Bool)
        (p : MvPolynomial (Fin m) (ZMod 2)),
        (∀ x : Fin m → Bool,
          MvPolynomial.eval (fun i => SelectorPolynomial.boolAsF₂ (x i)) p =
            if x = w then 1 else 0) →
        m ≤ MvPolynomial.totalDegree p) := by
  obtain ⟨p, hp, hmax, hvalue⟩ :=
    SelectorClauseOrder.first_failure_pointPolynomial_eval hn π
  refine ⟨p, hp, hmax, ?_, ?_, ?_, ?_⟩
  · intro x
    simpa [P06SelectorObstruction.firstFailure,
      P06SelectorObstruction.selectorPolynomial,
      P06SelectorObstruction.witnessBit] using hvalue x
  · exact SelectorPolynomial.pointPolynomial_totalDegree n
      (P06SelectorObstruction.witnessBit hn π p)
  · exact SelectorPolynomial.degree_one_ips_identity_poly n hn
  · intro m w p hpoint
    exact SelectorPolynomial.totalDegree_ge_n_of_singleton_eval m w p hpoint

#print axioms solution

theorem P06_SelectorObstruction {n : Nat} (hn : 2 ≤ n)
    (π : Equiv.Perm (Fin (2 * n))) :
    ∃ p : Fin (2 * n), P06SelectorObstruction.corePosition hn π p ∧
      (∀ q, P06SelectorObstruction.corePosition hn π q → q ≤ p) ∧
      (∀ x : Nat → Bool,
        (P06SelectorObstruction.firstFailure hn π p x ↔
          MvPolynomial.eval (fun j => SelectorPolynomial.boolAsF₂ (x j))
            (P06SelectorObstruction.selectorPolynomial hn π p) = 1) ∧
        (¬ P06SelectorObstruction.firstFailure hn π p x ↔
          MvPolynomial.eval (fun j => SelectorPolynomial.boolAsF₂ (x j))
            (P06SelectorObstruction.selectorPolynomial hn π p) = 0)) ∧
      MvPolynomial.totalDegree (P06SelectorObstruction.selectorPolynomial hn π p) = n ∧
      P06SelectorObstruction.nativeCombination n = 1 ∧
      (∀ (m : Nat) (w : Fin m → Bool)
        (p : MvPolynomial (Fin m) (ZMod 2)),
        (∀ x : Fin m → Bool,
          MvPolynomial.eval (fun i => SelectorPolynomial.boolAsF₂ (x i)) p =
            if x = w then 1 else 0) →
        m ≤ MvPolynomial.totalDegree p) := solution hn π

#print axioms P06_SelectorObstruction
