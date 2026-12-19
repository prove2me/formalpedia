-- Prove2me | solution 1 for P06_AllOrdersGroupedSelectorNativeCompleteResult
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T12:51:51.357172+00:00
-- url     : https://prove2.me/submissions/e1a94c6b-d35f-457e-906a-0f77ec6bcf18

import Definitions.hex_06.hex_10.Def_P06_AllOrdersGroupedSelectorNativeCompleteDefinition
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Algebra.MvPolynomial.Rename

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
    (p : Fin m) (hmax : ∀ q, core q → q ≤ p) :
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

end SelectorOrder

namespace SelectorPartial

theorem forward_witness_other_forward (i j : Nat)
    (hji : j ≠ i) :
    forwardDeletionWitness i j →
      forwardDeletionWitness i (j + 1) := by
  simp only [forwardDeletionWitness]
  omega

theorem deleted_forward_core_unique (n i : Nat) (hi : i + 1 < n)
    (x : Nat → Prop) (hleft : x 0) (hright : ¬ x (n - 1))
    (hedge : ∀ j, j + 1 < n → j ≠ i → x j → x (j + 1)) :
    ∀ j, j < n → (x j ↔ forwardDeletionWitness i j) := by
  have hpref : ∀ j, j ≤ i → x j := by
    intro j hji
    induction j with
    | zero => simpa using hleft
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

theorem forward_core_selector_singleton (n i : Nat) (hi : i + 1 < n)
    (x : Nat → Prop) :
    forwardCoreSelector n i x ↔
      ∀ j, j < n → (x j ↔ forwardDeletionWitness i j) := by
  constructor
  · intro hs
    rcases hs with ⟨hleft, hright, hedge, _, _⟩
    exact deleted_forward_core_unique n i hi x hleft hright hedge
  · intro hcoord
    have hleft : x 0 := (hcoord 0 (by omega)).mpr (by simp [forwardDeletionWitness])
    have hright : ¬ x (n - 1) := by
      intro hx
      have hw := (hcoord (n - 1) (by omega)).mp hx
      simp only [forwardDeletionWitness] at hw
      omega
    have hedge : ∀ j, j + 1 < n → j ≠ i → x j → x (j + 1) := by
      intro j hj hji hx
      have hwj := (hcoord j (by omega)).mp hx
      exact (hcoord (j + 1) hj).mpr (forward_witness_other_forward i j hji hwj)
    have hxi : x i := (hcoord i (by omega)).mpr (by simp [forwardDeletionWitness])
    have hnxi : ¬ x (i + 1) := by
      intro hx
      have hw := (hcoord (i + 1) hi).mp hx
      simp only [forwardDeletionWitness] at hw
      omega
    exact ⟨hleft, hright, hedge, hxi, hnxi⟩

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
  exact hright (hchain j hjn (n - 1) (by omega) (by omega) hx)

theorem deleted_right_core_unique (n : Nat) (_hn : 1 ≤ n)
    (x : Nat → Prop) (hleft : x 0)
    (hedge : ∀ j, j + 1 < n → x j → x (j + 1)) :
    ∀ j, j < n → x j := by
  intro j hjn
  induction j with
  | zero => simpa using hleft
  | succ j ih => exact hedge j (by omega) (ih (by omega))

theorem left_unit_core_selector_singleton (n : Nat) (hn : 1 ≤ n)
    (x : Nat → Prop) :
    leftUnitCoreSelector n x ↔ ∀ j, j < n → ¬ x j := by
  constructor
  · rintro ⟨_, hright, hedge⟩
    exact deleted_left_core_unique n hn x hright hedge
  · intro hall
    refine ⟨hall 0 (by omega), hall (n - 1) (by omega), ?_⟩
    intro j hj hx
    exact False.elim ((hall j (by omega)) hx)

theorem right_unit_core_selector_singleton (n : Nat) (hn : 1 ≤ n)
    (x : Nat → Prop) :
    rightUnitCoreSelector n x ↔ ∀ j, j < n → x j := by
  constructor
  · rintro ⟨hleft, _, hedge⟩
    exact deleted_right_core_unique n hn x hleft hedge
  · intro hall
    refine ⟨hall 0 (by omega), hall (n - 1) (by omega), ?_⟩
    intro j hj hx
    exact hall (j + 1) hj

end SelectorPartial

namespace SelectorClauseOrder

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

/-- The deletion point satisfies every non-core reverse implication. -/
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

/-- For every permutation of the labelled clauses, the full first-failure
selector at its final core clause is exactly the assignment on the finite
variable set obtained by deleting that clause. -/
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

end SelectorPolynomial

end
noncomputable section

namespace P06GroupedSelector

open SelectorPolynomial SelectorClauseOrder

private def slotTermExponent {n : Nat} {U : Type} (i : U) (e : Fin n →₀ Nat) :
    SourceVars n U →₀ Nat :=
  Finsupp.single (Sum.inr i) 1 + e.mapDomain Sum.inl

private def slotLinearSource {n : Nat} {U : Type} [Fintype U]
    (H : U → XPoly n) : SourcePoly n U :=
  ∑ i : U, (MvPolynomial.X (Sum.inr i) : SourcePoly n U) *
    MvPolynomial.rename Sum.inl (H i)

private theorem groupedLinearSource_eq_slot {n m k : Nat}
    (W : Fin m → XPoly n) (R : Fin k → XPoly n) :
    groupedLinearSource W R = slotLinearSource (Sum.elim W R) := by
  unfold groupedLinearSource slotLinearSource
  rw [Fintype.sum_sum_type]
  rfl

private theorem coeff_slotLinearSource {n : Nat} {U : Type} [Fintype U]
    [DecidableEq U] (H : U → XPoly n) (i : U) (e : Fin n →₀ Nat) :
    MvPolynomial.coeff (slotTermExponent i e) (slotLinearSource H) =
      MvPolynomial.coeff e (H i) := by
  classical
  unfold slotLinearSource
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single i]
  · rw [slotTermExponent, MvPolynomial.coeff_X_mul]
    exact MvPolynomial.coeff_rename_mapDomain Sum.inl Sum.inl_injective (H i) e
  · intro j hj hji
    rw [MvPolynomial.coeff_X_mul']
    have hnot : Sum.inr j ∉ (slotTermExponent i e).support := by
      rw [Finsupp.mem_support_iff]
      have hmap : Finsupp.mapDomain Sum.inl e (Sum.inr j) = 0 :=
        Finsupp.mapDomain_of_notMem_range e (Sum.inr j) (by simp)
      simp [slotTermExponent, hji, hmap]
    simp [hnot]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

private theorem coeff_groupedLinearSource {n m k : Nat}
    (W : Fin m → XPoly n) (R : Fin k → XPoly n)
    (j : Fin m) (e : Fin n →₀ Nat) :
    MvPolynomial.coeff (sourceTermExponent j e) (groupedLinearSource W R) =
      MvPolynomial.coeff e (W j) := by
  rw [groupedLinearSource_eq_slot]
  exact coeff_slotLinearSource (Sum.elim W R) (Sum.inl j) e

private theorem grouped_source_degree_lower_bound {n m k : Nat}
    (W : Fin m → XPoly n) (R : Fin k → XPoly n)
    (j : Fin m) (hW : W j ≠ 0) :
    MvPolynomial.totalDegree (W j) + 1 ≤
      MvPolynomial.totalDegree (groupedLinearSource W R) := by
  classical
  have hne : (W j).support.Nonempty := MvPolynomial.support_nonempty.mpr hW
  obtain ⟨e, he, hmax⟩ := (W j).support.exists_mem_eq_sup hne
    (fun e => e.sum (fun _ a => a))
  have hmem : sourceTermExponent (n := n) (m := m) (k := k) j e ∈
      (groupedLinearSource W R).support := by
    rw [MvPolynomial.mem_support_iff, coeff_groupedLinearSource]
    exact MvPolynomial.mem_support_iff.mp he
  have hdegree := MvPolynomial.le_totalDegree hmem
  let q := sourceTermExponent (n := n) (m := m) (k := k) j e
  have hsum : q.sum (fun _ a => a) = e.sum (fun _ a => a) + 1 := by
    rw [q.sum_fintype (fun _ a => a) (fun _ => rfl)]
    rw [e.sum_fintype (fun _ a => a) (fun _ => rfl)]
    simp [q, sourceTermExponent, Fintype.sum_sum_type,
      Finsupp.mapDomain_apply Sum.inl_injective,
      Finsupp.mapDomain_of_notMem_range, Finsupp.single_apply]
  rw [hsum] at hdegree
  unfold MvPolynomial.totalDegree
  rw [hmax]
  exact hdegree

end P06GroupedSelector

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

end SelectorPolynomial

/-- Standalone root theorem for the candidate package. -/
theorem groupedSolution {n : Nat} (hn : 2 ≤ n) :
    P06GroupedSelector.P06_AllOrdersGroupedSelectorSourceObstruction hn := by
  intro π
  obtain ⟨p, hp, hmax, hfirstFailure⟩ :=
    SelectorClauseOrder.first_failure_last_core_agreesOn hn π
  refine ⟨p, hp, hmax, ?_, ?_, ?_,
    SelectorPolynomial.degree_one_ips_identity_poly n hn⟩
  · intro x
    rw [hfirstFailure x, SelectorClauseOrder.agreesOn_iff_deletionBit
      (SelectorClauseOrder.orderedClause hn π p) hp x]
  · intro W hW
    exact SelectorPolynomial.totalDegree_ge_n_of_singleton_eval n
      (fun l : Fin n => SelectorClauseOrder.deletionBit
        (SelectorClauseOrder.orderedClause hn π p) l.val) W hW
  · intro m k W R j hW
    have hWdegree : n ≤ MvPolynomial.totalDegree (W j) :=
      SelectorPolynomial.totalDegree_ge_n_of_singleton_eval n
        (fun l : Fin n => SelectorClauseOrder.deletionBit
          (SelectorClauseOrder.orderedClause hn π p) l.val) (W j) hW
    have hWne : W j ≠ 0 := by
      intro hzero
      rw [hzero] at hWdegree
      simp at hWdegree
      omega
    have hGrouped := P06GroupedSelector.grouped_source_degree_lower_bound W R j hWne
    omega

#print axioms groupedSolution

noncomputable section

namespace SelectorNativeLinearIPS

open SelectorClauseOrder SelectorPolynomial

theorem foldl_add_map {α β : Type} [AddCommMonoid α]
    (xs : List β) (f : β → α) (a : α) :
    xs.foldl (fun acc x => acc + f x) a = a + (xs.map f).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      ac_rfl

theorem addFold_eq_fin_sum {m : Nat} (hm : 1 ≤ m) :
    addFold hm = ∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) SelectorPolynomial.F₂) := by
  rw [addFold, foldl_add_map, addInputList]
  rw [← List.ofFn_comp', Fin.sum_ofFn]
  have hsplit :
      (∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) SelectorPolynomial.F₂)) =
        MvPolynomial.X ⟨0, hm⟩ +
          ∑ i : Fin (m - 1),
            (MvPolynomial.X (Fin.cast (Nat.sub_add_cancel hm) (Fin.succ i)) :
              MvPolynomial (Fin m) SelectorPolynomial.F₂) := by
    let h : m - 1 + 1 = m := Nat.sub_add_cancel hm
    let e : Fin m ≃ Fin (m - 1 + 1) :=
      { toFun := Fin.cast h.symm
        invFun := Fin.cast h
        left_inv := by intro i; simp
        right_inv := by intro i; simp }
    have hcast :
        (∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) SelectorPolynomial.F₂)) =
          ∑ i : Fin (m - 1 + 1),
            (MvPolynomial.X (Fin.cast h i) : MvPolynomial (Fin m) SelectorPolynomial.F₂) :=
      Fintype.sum_equiv e _ _ (by intro i; simp [e, h])
    calc
      _ = ∑ i : Fin (m - 1 + 1),
          (MvPolynomial.X (Fin.cast h i) : MvPolynomial (Fin m) SelectorPolynomial.F₂) := hcast
      _ = MvPolynomial.X ⟨0, hm⟩ +
          ∑ i : Fin (m - 1),
            (MvPolynomial.X (Fin.cast h (Fin.succ i)) :
              MvPolynomial (Fin m) SelectorPolynomial.F₂) := by
        rw [Fin.sum_univ_succ]
        simp [Fin.cast, h]
  exact hsplit.symm

theorem inputGateIds_length (m : Nat) : (inputGateIds m).length = m := by
  simp [inputGateIds]

theorem addGateList_length (m : Nat) : (addGateList m).length = m - 1 := by
  simp [addGateList]

theorem dagNodeCount_selector (n : Nat) :
    dagNodeCount (2 * n) = 4 * n - 1 := by
  simp [dagNodeCount]
  omega

theorem inputGateIds_distinct {m : Nat} :
    Function.Injective (fun i : Fin m => i.val) := Fin.val_injective

theorem addGateIds_distinct {m : Nat} :
    Function.Injective (addGateId m : Fin (m - 1) → Nat) := by
  intro i j hij
  apply Fin.ext
  dsimp [addGateId] at hij
  omega

theorem input_add_gate_ids_disjoint {m : Nat} (i : Fin m) (t : Fin (m - 1)) :
    i.val ≠ addGateId m t := by
  dsimp [addGateId]
  omega

theorem addGate_inputs_precede {m : Nat} (hm : 2 ≤ m) (t : Fin (m - 1)) :
    (addGateAt m t).left < addGateId m t ∧
      (addGateAt m t).right < addGateId m t := by
  constructor
  · dsimp [addGateAt, addGateId]
    split <;> omega
  · dsimp [addGateAt, addGateId]
    omega

theorem dagPrefix_succ {m k : Nat} (hm : 0 < m) (hk : k + 1 ≤ m) :
    dagPrefix m (k + 1) hm =
      dagPrefix m k hm +
        (MvPolynomial.X ⟨k, by omega⟩ : MvPolynomial (Fin m) SelectorPolynomial.F₂) := by
  simp only [dagPrefix, Finset.sum_range_succ]
  congr 1
  apply congrArg
  apply Fin.ext
  exact Nat.mod_eq_of_lt (by omega : k < m)

theorem dagPrefix_eq_fin_sum {m : Nat} (hm : 0 < m) :
    dagPrefix m m hm =
      ∑ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) SelectorPolynomial.F₂) := by
  symm
  simpa [dagPrefix, Nat.mod_eq_of_lt] using
    (Fin.sum_univ_eq_sum_range
      (fun i : Nat => (MvPolynomial.X ⟨i % m, Nat.mod_lt i hm⟩ :
        MvPolynomial (Fin m) SelectorPolynomial.F₂)) m)

theorem dagFinalValue_eq_sourceSum {n : Nat} (hn : 2 ≤ n) :
    dagFinalValue hn = sourceSum n := by
  change dagAddValue (2 * n) (by omega) ⟨2 * n - 2, by omega⟩ = sourceSum n
  simp only [dagAddValue, Fin.val_mk]
  rw [Nat.sub_add_cancel (show 2 ≤ 2 * n by omega)]
  exact dagPrefix_eq_fin_sum (by omega)

theorem dagLeftRef_id (m : Nat) (t : Fin (m - 1)) :
    dagRefId m (dagLeftRef m t) = (addGateAt m t).left := by
  by_cases ht : t.val = 0 <;> simp [dagRefId, dagLeftRef, addGateAt, ht] <;> omega

theorem dagRightRef_id (m : Nat) (t : Fin (m - 1)) :
    dagRefId m (dagRightRef m t) = (addGateAt m t).right := by
  simp [dagRefId, dagRightRef, addGateAt]

theorem dagLeftRef_value (m : Nat) (hm : 0 < m) (t : Fin (m - 1)) :
    dagNodeValue m hm (dagLeftRef m t) = dagPrefix m (t.val + 1) hm := by
  by_cases ht : t.val = 0
  · simp [dagNodeValue, dagLeftRef, ht, dagPrefix]
  · have hv : t.val - 1 + 2 = t.val + 1 := by omega
    simp [dagNodeValue, dagLeftRef, ht, dagAddValue, hv]

theorem dagRightRef_value (m : Nat) (hm : 0 < m) (t : Fin (m - 1)) :
    dagNodeValue m hm (dagRightRef m t) =
      MvPolynomial.X ⟨t.val + 1, by omega⟩ := by
  simp [dagNodeValue, dagRightRef]

theorem dagAddValue_uses_recorded_refs {m : Nat} (hm : 0 < m) (t : Fin (m - 1)) :
    dagAddValue m hm t =
      dagNodeValue m hm (dagLeftRef m t) + dagNodeValue m hm (dagRightRef m t) := by
  calc
    dagAddValue m hm t =
        dagPrefix m (t.val + 1) hm +
          (MvPolynomial.X ⟨t.val + 1, by omega⟩ :
            MvPolynomial (Fin m) SelectorPolynomial.F₂) := by
      simpa [dagAddValue, Nat.add_assoc] using
        (dagPrefix_succ hm (k := t.val + 1) (by omega : t.val + 1 + 1 ≤ m))
    _ = dagNodeValue m hm (dagLeftRef m t) +
        dagNodeValue m hm (dagRightRef m t) := by
      rw [dagLeftRef_value, dagRightRef_value]

def aeval_sourceSum {n : Nat} (f : Fin (2 * n) → Poly) :
    MvPolynomial.aeval f (sourceSum n) = ∑ j : Fin (2 * n), f j := by
  simp [sourceSum]

theorem zero_source_substitution {n : Nat} : zeroCertificate (n := n) = 0 := by
  simp [zeroCertificate, aeval_sourceSum, zeroSourceMap]

theorem clauseViolation_sum {n : Nat} (hn : 2 ≤ n) :
    (∑ c : SelectorClauseOrder.Clause n, clauseViolation c) =
      (∑ i ∈ Finset.range (n - 1),
        (SelectorPolynomial.forwardViolation (MvPolynomial.X i) (MvPolynomial.X (i + 1)) +
         SelectorPolynomial.reverseViolation (MvPolynomial.X i) (MvPolynomial.X (i + 1)))) +
        (1 - MvPolynomial.X 0) + MvPolynomial.X (n - 1) := by
  classical
  have hforward :
      (∑ i : Fin (n - 1),
        SelectorPolynomial.forwardViolation (MvPolynomial.X i.val)
          (MvPolynomial.X (i.val + 1))) =
      ∑ i ∈ Finset.range (n - 1),
        SelectorPolynomial.forwardViolation (MvPolynomial.X i) (MvPolynomial.X (i + 1)) := by
    simpa using (Fin.sum_univ_eq_sum_range
      (fun i => SelectorPolynomial.forwardViolation (MvPolynomial.X i)
        (MvPolynomial.X (i + 1))) (n - 1))
  have hreverse :
      (∑ i : Fin (n - 1),
        SelectorPolynomial.reverseViolation (MvPolynomial.X i.val)
          (MvPolynomial.X (i.val + 1))) =
      ∑ i ∈ Finset.range (n - 1),
        SelectorPolynomial.reverseViolation (MvPolynomial.X i) (MvPolynomial.X (i + 1)) := by
    simpa using (Fin.sum_univ_eq_sum_range
      (fun i => SelectorPolynomial.reverseViolation (MvPolynomial.X i)
        (MvPolynomial.X (i + 1))) (n - 1))
  simp only [SelectorClauseOrder.Clause, Fintype.sum_sum_type]
  simp only [clauseViolation, SelectorClauseOrder.leftUnit, SelectorClauseOrder.rightUnit,
    SelectorClauseOrder.forward, SelectorClauseOrder.reverse, Fintype.sum_unique]
  rw [hforward, hreverse]
  rw [← Finset.sum_add_distrib]
  ac_rfl

theorem native_certificate_identity {n : Nat} (hn : 2 ≤ n)
    (π : Equiv.Perm (Fin (2 * n))) : nativeCertificate hn π = 1 := by
  calc
    nativeCertificate hn π =
        ∑ j : Fin (2 * n), clauseViolation (SelectorClauseOrder.orderedClause hn π j) := by
      simp [nativeCertificate, aeval_sourceSum, nativeSourceMap]
    _ = ∑ c : SelectorClauseOrder.Clause n, clauseViolation c :=
      Fintype.sum_equiv (π.trans (SelectorClauseOrder.clauseEquivFin n hn))
        (fun j => clauseViolation (SelectorClauseOrder.orderedClause hn π j))
        (fun c => clauseViolation c) (by intro j; rfl)
    _ = (∑ i ∈ Finset.range (n - 1),
        (SelectorPolynomial.forwardViolation (MvPolynomial.X i) (MvPolynomial.X (i + 1)) +
         SelectorPolynomial.reverseViolation (MvPolynomial.X i) (MvPolynomial.X (i + 1)))) +
          (1 - MvPolynomial.X 0) + MvPolynomial.X (n - 1) :=
      clauseViolation_sum hn
    _ = 1 := SelectorPolynomial.degree_one_ips_identity_poly n hn

theorem sourceSum_totalDegree {n : Nat} (hn : 2 ≤ n) :
    MvPolynomial.totalDegree (sourceSum n) = 1 := by
  classical
  have hupper : MvPolynomial.totalDegree (sourceSum n) ≤ 1 := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro j hj
    simp
  let e : Fin (2 * n) →₀ Nat :=
    Finsupp.single (⟨0, by omega⟩ : Fin (2 * n)) 1
  have hcoeff : MvPolynomial.coeff e (sourceSum n) = 1 := by
    unfold sourceSum
    rw [MvPolynomial.coeff_sum,
      Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 * n))]
    · simp [e]
    · intro j hj hjne
      simp [e, hjne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  have hmem : e ∈ (sourceSum n).support := MvPolynomial.mem_support_iff.mpr (by
    rw [hcoeff]
    exact one_ne_zero)
  have hdegree : 1 ≤ MvPolynomial.totalDegree (sourceSum n) := by
    have hle := MvPolynomial.le_totalDegree hmem
    simpa [e] using hle
  exact Nat.le_antisymm hupper hdegree

theorem inputSource_fold_equals_source {n : Nat} (hn : 2 ≤ n) :
    addFold (by omega : 1 ≤ 2 * n) = sourceSum n := by
  simpa [sourceSum] using (addFold_eq_fin_sum (m := 2 * n) (by omega))

theorem encodeInputGate_length_bound {m w : Nat} (i : Fin m)
    (hw : 0 < w) (hi : i.val < 2 ^ w) :
    (encodeInputGate i).length ≤ 1 + w := by
  simp only [encodeInputGate, List.length_cons]
  have hlen := Nat.toDigits_length 2 i.val w hw hi
  omega

theorem encodeAddGate_length_bound {m w : Nat} (t : Fin (m - 1))
    (hw : 0 < w) (hl : (addGateAt m t).left < 2 ^ w)
    (hr : (addGateAt m t).right < 2 ^ w) :
    (encodeAddGate m t).length ≤ 2 + 2 * w := by
  simp only [encodeAddGate, List.length_cons, List.length_append]
  have hleft := Nat.toDigits_length 2 (addGateAt m t).left w hw hl
  have hright := Nat.toDigits_length 2 (addGateAt m t).right w hw hr
  omega

theorem clog_two_le_log2_succ {x : Nat} (hx : 1 < x) :
    Nat.clog 2 x ≤ Nat.log2 x + 1 := by
  apply (Nat.clog_le_iff_le_pow Nat.one_lt_two).2
  have hpow : x < 2 ^ (Nat.log 2 x + 1) := by
    apply (Nat.log_lt_iff_lt_pow Nat.one_lt_two (by omega : x ≠ 0)).1
    omega
  rw [Nat.log2_eq_log_two]
  omega

theorem dagEncodingBitLength_selector_upper {n : Nat} (hn : 2 ≤ n) :
    dagEncodingBitLength (2 * n) ≤
      (4 * n - 1) * (2 + 2 * Nat.clog 2 (4 * n)) := by
  let m := 2 * n
  let w := Nat.clog 2 (4 * n)
  have hm : 2 ≤ m := by dsimp [m]; omega
  have hw : 0 < w := Nat.clog_pos Nat.one_lt_two (by omega)
  have hpow : 4 * n ≤ 2 ^ w := by
    dsimp [w]
    exact (Nat.clog_le_iff_le_pow Nat.one_lt_two).1 le_rfl
  have hin : ∀ i : Fin m, i.val < 2 ^ w := by
    intro i
    have : i.val < 4 * n := by dsimp [m]; omega
    omega
  have hadd : ∀ t : Fin (m - 1),
      (addGateAt m t).left < 2 ^ w ∧ (addGateAt m t).right < 2 ^ w := by
    intro t
    have hprev := addGate_inputs_precede (m := m) hm t
    have hid : addGateId m t < 4 * n := by
      change m + t.val < 4 * n
      omega
    constructor <;> omega
  have hinputs :
      (∑ i : Fin m, (encodeInputGate i).length) ≤ m * (2 + 2 * w) := by
    have hwidth : 1 + w ≤ 2 + 2 * w := by omega
    apply le_trans ?_ (Nat.mul_le_mul_left m hwidth)
    calc
      _ ≤ ∑ _i : Fin m, (1 + w) := by
        apply Finset.sum_le_sum
        intro i hi
        exact encodeInputGate_length_bound i hw (hin i)
      _ = m * (1 + w) := by simp
  have hadds :
      (∑ t : Fin (m - 1), (encodeAddGate m t).length) ≤
        (m - 1) * (2 + 2 * w) := by
    calc
      _ ≤ ∑ _t : Fin (m - 1), (2 + 2 * w) := by
        apply Finset.sum_le_sum
        intro t ht
        exact encodeAddGate_length_bound t hw (hadd t).1 (hadd t).2
      _ = (m - 1) * (2 + 2 * w) := by simp
  have hsum : dagEncodingBitLength m ≤ dagNodeCount m * (2 + 2 * w) := by
    unfold dagEncodingBitLength dagNodeCount
    calc
      _ ≤ m * (2 + 2 * w) + (m - 1) * (2 + 2 * w) :=
        Nat.add_le_add hinputs hadds
      _ = (m + (m - 1)) * (2 + 2 * w) := by rw [Nat.add_mul]
  calc
    dagEncodingBitLength (2 * n) ≤ dagNodeCount (2 * n) *
        (2 + 2 * Nat.clog 2 (4 * n)) := by simpa [m, w] using hsum
    _ = (4 * n - 1) * (2 + 2 * Nat.clog 2 (4 * n)) := by
      rw [dagNodeCount_selector]

theorem dagEncoding_packet_count (m : Nat) :
    (dagEncoding m).length = dagNodeCount m := by
  simp [dagEncoding, dagNodeCount]

theorem dagEncodingBitLength_eq_packet_lengths (m : Nat) :
    ((dagEncoding m).map List.length).sum = dagEncodingBitLength m := by
  simp only [dagEncoding, dagEncodingBitLength, List.map_append, List.sum_append]
  rw [← List.ofFn_comp', Fin.sum_ofFn, ← List.ofFn_comp', Fin.sum_ofFn]

theorem dagEncodingBitLength_selector_log_upper {n : Nat} (hn : 2 ≤ n) :
    dagEncodingBitLength (2 * n) ≤
      (4 * n - 1) * (4 + 2 * Nat.log2 (4 * n)) := by
  have hw := clog_two_le_log2_succ (x := 4 * n) (by omega)
  have hwidth : 2 + 2 * Nat.clog 2 (4 * n) ≤ 4 + 2 * Nat.log2 (4 * n) := by omega
  calc
    dagEncodingBitLength (2 * n) ≤
        (4 * n - 1) * (2 + 2 * Nat.clog 2 (4 * n)) :=
      dagEncodingBitLength_selector_upper hn
    _ ≤ (4 * n - 1) * (4 + 2 * Nat.log2 (4 * n)) :=
      Nat.mul_le_mul_left _ hwidth

theorem sourceNativeComplete {n : Nat} (hn : 2 ≤ n) :
    ∀ π : Equiv.Perm (Fin (2 * n)),
      P06_AllOrdersGroupedSelectorNativeCompleteDefinition n hn π := by
  intro π
  refine
    { groupedLower := groupedSolution hn
      zeroSlotsEvaluateToZero := zero_source_substitution
      nativeSlotsEvaluateToOne := native_certificate_identity hn π
      sourceOrdinaryDegree := sourceSum_totalDegree hn
      sequentialFoldEqualsSource := inputSource_fold_equals_source hn
      inputGateNumber := inputGateIds_length (2 * n)
      additionGateNumber := addGateList_length (2 * n)
      totalGateNumber := dagNodeCount_selector n
      inputGateIdentifiersInjective := inputGateIds_distinct
      additionGateIdentifiersInjective := addGateIds_distinct
      inputAndAdditionIdentifiersDisjoint := input_add_gate_ids_disjoint
      allAdditionReferencesAreEarlier := ?_
      additionSemanticsFollowsReferences :=
        dagAddValue_uses_recorded_refs (m := 2 * n) (by omega)
      finalDagNodeEqualsSource := dagFinalValue_eq_sourceSum hn
      encodingPacketCount := dagEncoding_packet_count (2 * n)
      encodingLengthIsPacketSum := dagEncodingBitLength_eq_packet_lengths (2 * n)
      encodingBinaryCharacterCountBound := dagEncodingBitLength_selector_log_upper hn }
  intro t
  exact addGate_inputs_precede (by omega) t

end SelectorNativeLinearIPS

/-- Global root theorem expected by the machine publisher. -/
theorem solution {n : Nat} (hn : 2 ≤ n) :
    ∀ π : Equiv.Perm (Fin (2 * n)),
      SelectorNativeLinearIPS.P06_AllOrdersGroupedSelectorNativeCompleteDefinition n hn π :=
  SelectorNativeLinearIPS.sourceNativeComplete hn

#print axioms solution
