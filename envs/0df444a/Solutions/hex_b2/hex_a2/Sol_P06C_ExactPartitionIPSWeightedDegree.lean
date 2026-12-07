-- Prove2me | solution 1 for P06C_ExactPartitionIPSWeightedDegree
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-06T16:31:55.053577+00:00
-- url     : https://prove2.me/submissions/2881cf75-152a-41fc-897d-21df351a27b2

import Definitions.hex_00.hex_64.Def_P06C_ExactViolationPartitionIPS
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace P06C

open MvPolynomial


theorem indicatorValue_eq_eval {n : ℕ} {K : Type} [Field K]
    (clause : Finset (Fin n × Bool)) (a : Point n) :
    indicatorValue clause a =
      MvPolynomial.eval (fun i => bitValue (a i))
        (clauseIndicator (K := K) clause) := by
  simp only [indicatorValue, clauseIndicator, MvPolynomial.eval_prod]
  apply Finset.prod_congr rfl
  intro ℓ hℓ
  cases hs : ℓ.2 <;> cases ha : a ℓ.1 <;>
    simp [bitValue, hs, ha, MvPolynomial.eval_X]

theorem prod_zero_or_one {ι K : Type} [Field K] (s : Finset ι)
    (f : ι → K) (hf : ∀ i ∈ s, f i = 0 ∨ f i = 1) :
    (∏ i ∈ s, f i) = 0 ∨ (∏ i ∈ s, f i) = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    have hi := hf i (by simp)
    have hs := ih (by
      intro j hj
      exact hf j (by simp [hj]))
    rw [Finset.prod_insert his]
    rcases hi with hi | hi <;> rcases hs with hs | hs <;>
      simp [hi, hs]

theorem prod01_eq_one_all_factors {ι K : Type} [Field K] (s : Finset ι)
    (f : ι → K) (hf : ∀ i ∈ s, f i = 0 ∨ f i = 1)
    (hprod : (∏ i ∈ s, f i) = 1) :
    ∀ i ∈ s, f i = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    have hi := hf i (by simp)
    have hprod' : f i * (∏ j ∈ s, f j) = 1 := by
      simpa [Finset.prod_insert his] using hprod
    have hfactor : f i = 1 := by
      rcases hi with hzero | hone
      · simp [hzero] at hprod'
      · exact hone
    have hs : (∏ j ∈ s, f j) = 1 := by
      simpa [hfactor] using hprod'
    intro j hj
    by_cases hji : j = i
    · simpa [hji] using hfactor
    · exact ih (fun k hk => hf k (by simp [hk])) hs j (by simpa [hji] using hj)

theorem indicatorValue_eq_one_iff_violates {n : ℕ} {K : Type} [Field K]
    (clause : Finset (Fin n × Bool)) (a : Point n) :
    indicatorValue (K := K) clause a = 1 ↔ violates clause a := by
  constructor
  · intro hvalue
    unfold indicatorValue at hvalue
    have hterms := prod01_eq_one_all_factors clause
      (fun ℓ => if a ℓ.1 = ℓ.2 then (0 : K) else 1)
      (by intro ℓ hℓ; by_cases h : a ℓ.1 = ℓ.2 <;> simp [h]) hvalue
    intro ℓ hℓ
    by_contra h
    have := hterms ℓ hℓ
    simp [h] at this
  · intro hviol
    change (∏ ℓ ∈ clause, if a ℓ.1 = ℓ.2 then (0 : K) else 1) = 1
    apply Finset.prod_eq_one
    intro ℓ hℓ
    simp [hviol ℓ hℓ]

theorem indicatorValue_eq_zero_iff_not_violates {n : ℕ} {K : Type} [Field K]
    (clause : Finset (Fin n × Bool)) (a : Point n) :
    indicatorValue (K := K) clause a = 0 ↔ ¬ violates clause a := by
  constructor
  · intro hzero hviol
    have hone := (indicatorValue_eq_one_iff_violates (K := K) clause a).mpr hviol
    rw [hzero] at hone
    exact zero_ne_one hone
  · intro hnot
    rcases prod_zero_or_one clause
      (fun ℓ => if a ℓ.1 = ℓ.2 then (0 : K) else 1)
      (by intro ℓ hℓ; by_cases h : a ℓ.1 = ℓ.2 <;> simp [h]) with hzero | hone
    · change indicatorValue (K := K) clause a = 0
      exact hzero
    · change indicatorValue (K := K) clause a = 1 at hone
      exact False.elim (hnot ((indicatorValue_eq_one_iff_violates (K := K) clause a).mp hone))


theorem eval_eval₂_comp {σ τ : Type} {K : Type} [CommSemiring K]
    (p : MvPolynomial σ K) (f : σ → MvPolynomial τ K) (a : τ → K) :
    MvPolynomial.eval a (MvPolynomial.eval₂ C f p) =
      MvPolynomial.eval (fun i => MvPolynomial.eval a (f i)) p := by
  rw [MvPolynomial.eval_eval₂]
  have hcomp : (MvPolynomial.eval a).comp C = RingHom.id K := by
    ext x
    simp
  rw [hcomp, MvPolynomial.eval₂_id]

theorem eval₂_apply_at_std {n : ℕ} {J K : Type} [Field K]
    (φ : Var n J → BooleanFunctions n K)
    (c : MvPolynomial (Var n J) K) (a : Point n) :
    (MvPolynomial.eval₂ constantHom φ c) a =
      MvPolynomial.eval (fun v => φ v a) c := by
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval_eq]
  simp [constantHom, Pi.ringHom]

theorem standardCertificate_implies_booleanCertificate {n : ℕ} {J K : Type}
    [Field K] (clauses : J → Finset (Fin n × Bool))
    (c : MvPolynomial (Var n J) K)
    (hc : isStandardCertificate clauses c) : isCertificate clauses c := by
  constructor
  · ext a
    have h := congrArg (MvPolynomial.eval (fun i => bitValue (a i))) hc.1
    rw [eval_eval₂_comp] at h
    have hmap : ∀ v, MvPolynomial.eval (fun i => bitValue (a i))
        (formalSourceZero (n := n) (J := J) (K := K) v) =
          sourceZero (n := n) (J := J) (K := K) v a := by
      intro v
      cases v with
      | inl s =>
        cases s with
        | inl i =>
          simp [formalSourceZero, sourceZero, xValue, bitValue, MvPolynomial.eval_X]
        | inr j => simp [formalSourceZero, sourceZero]
      | inr i => simp [formalSourceZero, sourceZero]
    rw [show (fun v => MvPolynomial.eval (fun i => bitValue (a i))
        (formalSourceZero (n := n) (J := J) (K := K) v)) =
        (fun v => sourceZero (n := n) (J := J) (K := K) v a) from funext hmap] at h
    rw [eval₂_apply_at_std]
    simpa using h
  · ext a
    have h := congrArg (MvPolynomial.eval (fun i => bitValue (a i))) hc.2
    rw [eval_eval₂_comp] at h
    have hmap : ∀ v, MvPolynomial.eval (fun i => bitValue (a i))
        (formalSourceSubstitution clauses (K := K) v) =
          sourceSubstitution (K := K) clauses v a := by
      intro v
      cases v with
      | inl s =>
        cases s with
        | inl i =>
          simp [formalSourceSubstitution, sourceSubstitution, xValue, bitValue,
            MvPolynomial.eval_X]
        | inr j =>
          simpa [formalSourceSubstitution, sourceSubstitution, clauseValue]
            using (indicatorValue_eq_eval (K := K) (clauses j) a).symm
      | inr i =>
        cases ha : a i <;> simp [formalSourceSubstitution, sourceSubstitution,
          bitValue, ha, MvPolynomial.eval_X]
    rw [show (fun v => MvPolynomial.eval (fun i => bitValue (a i))
        (formalSourceSubstitution clauses (K := K) v)) =
        (fun v => sourceSubstitution (K := K) clauses v a) from funext hmap] at h
    rw [eval₂_apply_at_std]
    simpa using h

theorem clauseIndicator_degreeOf_le_one {n : ℕ} {K : Type} [Field K]
    (clause : Finset (Fin n × Bool)) (hform : wellFormed clause) (i : Fin n) :
    MvPolynomial.degreeOf i (clauseIndicator (K := K) clause) ≤ 1 := by
  classical
  have hcard : (clause.filter fun ℓ => ℓ.1 = i).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro ℓ hℓ ℓ' hℓ'
    have hℓi := (Finset.mem_filter.mp hℓ).2
    have hℓ'i := (Finset.mem_filter.mp hℓ').2
    have hℓc := (Finset.mem_filter.mp hℓ).1
    have hℓ'c := (Finset.mem_filter.mp hℓ').1
    rcases ℓ with ⟨v, s⟩
    rcases ℓ' with ⟨v', s'⟩
    simp only [Prod.mk.injEq]
    have hv : v = i := hℓi
    have hv' : v' = i := hℓ'i
    subst v
    subst v'
    by_cases hs : s = s'
    · simp [hs]
    · cases s <;> cases s' <;> simp_all [wellFormed]
  calc
    MvPolynomial.degreeOf i (clauseIndicator (K := K) clause) ≤
        ∑ ℓ ∈ clause, MvPolynomial.degreeOf i
          (if ℓ.2 then (1 - X ℓ.1 : MvPolynomial (Fin n) K) else X ℓ.1) := by
      exact MvPolynomial.degreeOf_prod_le i clause
        (fun ℓ => if ℓ.2 then (1 - X ℓ.1 : MvPolynomial (Fin n) K) else X ℓ.1)
    _ ≤ ∑ ℓ ∈ clause, if ℓ.1 = i then 1 else 0 := by
      apply Finset.sum_le_sum
      intro ℓ hℓ
      by_cases h : ℓ.1 = i
      · cases ℓ.2
        · simp [MvPolynomial.degreeOf_X, h]
        · calc
            MvPolynomial.degreeOf i
                (1 - X ℓ.1 : MvPolynomial (Fin n) K) ≤
                  max (MvPolynomial.degreeOf i (1 : MvPolynomial (Fin n) K))
                    (MvPolynomial.degreeOf i (X ℓ.1)) :=
              MvPolynomial.degreeOf_sub_le i _ _
            _ ≤ if ℓ.1 = i then 1 else 0 := by simp [MvPolynomial.degreeOf_X, h]
      · have hne : i ≠ ℓ.1 := Ne.symm h
        cases ℓ.2
        · simp [MvPolynomial.degreeOf_X, hne]
        · have hX : MvPolynomial.degreeOf i (X ℓ.1 : MvPolynomial (Fin n) K) = 0 := by
            simp [MvPolynomial.degreeOf_X, hne]
          calc
            MvPolynomial.degreeOf i
                (1 - X ℓ.1 : MvPolynomial (Fin n) K) ≤
                  max (MvPolynomial.degreeOf i (1 : MvPolynomial (Fin n) K))
                    (MvPolynomial.degreeOf i (X ℓ.1)) :=
              MvPolynomial.degreeOf_sub_le i _ _
            _ = 0 := by simp [hX]
            _ ≤ if ℓ.1 = i then 1 else 0 := by simp [h]
    _ = (clause.filter fun ℓ => ℓ.1 = i).card := by simp
    _ ≤ 1 := hcard

theorem clauseIndicator_totalDegree_eq_card {n : ℕ} {K : Type} [Field K]
    (clause : Finset (Fin n × Bool)) :
    (clauseIndicator (K := K) clause).totalDegree = clause.card := by
  classical
  let factor : (Fin n × Bool) → MvPolynomial (Fin n) K :=
    fun ℓ => if ℓ.2 then 1 - X ℓ.1 else X ℓ.1
  have hdegree (i : Fin n) : (1 - X i : MvPolynomial (Fin n) K).totalDegree = 1 := by
    have hdeg : MvPolynomial.degreeOf i (1 - X i : MvPolynomial (Fin n) K) = 1 := by
      rw [show (1 - X i : MvPolynomial (Fin n) K) = (-X i) + 1 by ring]
      have hlt : (1 : MvPolynomial (Fin n) K).degreeOf i <
          (-X i : MvPolynomial (Fin n) K).degreeOf i := by simp
      simpa using (MvPolynomial.degreeOf_add_eq_of_degreeOf_lt
        (p := (-X i : MvPolynomial (Fin n) K)) (q := (1 : MvPolynomial (Fin n) K)) hlt)
    apply le_antisymm
    · exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)
    · rw [← hdeg]
      exact MvPolynomial.degreeOf_le_totalDegree _ _
  have hfactor : ∀ ℓ, (factor ℓ).totalDegree = 1 ∧ factor ℓ ≠ 0 := by
    intro ℓ
    constructor
    · by_cases hs : ℓ.2
      · simp [factor, hs, hdegree]
      · simp [factor, hs]
    · by_cases hs : ℓ.2
      · intro hzero
        have heval := congrArg (MvPolynomial.eval (fun _ : Fin n => (0 : K))) hzero
        have hfalse : (1 : K) = 0 := by
          simpa [factor, hs] using heval
        exact one_ne_zero hfalse
      · simp [factor, hs, MvPolynomial.X_ne_zero]
  have hnonzero : ∀ s : Finset (Fin n × Bool),
      (∏ ℓ ∈ s, factor ℓ) ≠ (0 : MvPolynomial (Fin n) K) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert ℓ s hℓs ih =>
      rw [Finset.prod_insert hℓs]
      exact mul_ne_zero (hfactor ℓ).2 ih
  have hprod : ∀ s : Finset (Fin n × Bool),
      (∏ ℓ ∈ s, factor ℓ).totalDegree = s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert ℓ s hℓs ih =>
      rw [Finset.prod_insert hℓs]
      rw [MvPolynomial.totalDegree_mul_of_isDomain (hfactor ℓ).2 (hnonzero s)]
      rw [ih, (hfactor ℓ).1]
      rw [Finset.card_insert_of_notMem hℓs]
      omega
  change (∏ ℓ ∈ clause, factor ℓ).totalDegree = clause.card
  exact hprod clause


theorem upperCertificate_isCertificate {n : ℕ} {J K : Type}
    [Field K] [Fintype J] (clauses : J → Finset (Fin n × Bool))
    (hpart : exactViolationPartition clauses) :
    isCertificate clauses (upperCertificate (n := n) (J := J) (K := K)) := by
  constructor
  · ext a
    simp [upperCertificate, sourceZero, MvPolynomial.eval₂_sum,
      MvPolynomial.eval₂_X, constantHom, Pi.ringHom]
  · ext a
    simp [upperCertificate, sourceSubstitution, clauseValue,
      MvPolynomial.eval₂_sum, MvPolynomial.eval₂_X, constantHom, Pi.ringHom]
    obtain ⟨j, hj, huniq⟩ := hpart a
    have hv := (indicatorValue_eq_one_iff_violates (K := K) (clauses j) a).mpr hj
    have hrest : ∀ j', j' ≠ j → indicatorValue (K := K) (clauses j') a = 0 := by
      intro j' hne
      apply (indicatorValue_eq_zero_iff_not_violates (K := K) (clauses j') a).mpr
      intro hviol
      exact hne (huniq j' hviol)
    rw [Finset.sum_eq_single j]
    · simpa [hv]
    · intro j' hj' hne
      exact hrest j' hne
    · intro hjnot
      exact (hjnot (Finset.mem_univ j)).elim

theorem eval_eq_of_support_exponent_zero {σ : Type} {K : Type} [CommSemiring K]
    (p : MvPolynomial σ K) (y : σ) (a b : σ → K)
    (hab : ∀ i, i ≠ y → a i = b i)
    (hp : ∀ m ∈ p.support, m y = 0) :
    MvPolynomial.eval a p = MvPolynomial.eval b p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
  apply Finset.sum_congr rfl
  intro m hm
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  have hmy : m y = 0 := hp m hm
  have hiy : i ≠ y := by
    intro h
    subst i
    have : m y ≠ 0 := Finsupp.mem_support_iff.mp hi
    exact this hmy
  rw [hab i hiy]

theorem monomialWeight_ge {n : ℕ} {J : Type} (width : J → ℕ)
    (m : Var n J →₀ ℕ) (y : Var n J) (hy : y ∈ m.support) :
    variableWeight width y ≤ monomialWeight width m := by
  have hm : 1 ≤ m y := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hy)
  have hmul : variableWeight width y ≤ m y * variableWeight width y := by
    simpa using Nat.mul_le_mul_right (variableWeight width y) hm
  exact hmul.trans (Finset.single_le_sum
    (s := m.support) (f := fun v => m v * variableWeight width v)
    (fun v hv => Nat.zero_le _) hy)

theorem eval₂_apply_at {n : ℕ} {J K : Type} [Field K]
    (φ : Var n J → BooleanFunctions n K)
    (c : MvPolynomial (Var n J) K) (a : Point n) :
    (MvPolynomial.eval₂ constantHom φ c) a =
      MvPolynomial.eval (fun v => φ v a) c := by
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval_eq]
  simp [constantHom, Pi.ringHom]

theorem certificateDegree_ge_clauseWidth {n : ℕ} {J K : Type}
    [Field K] [Fintype J]
    (clauses : J → Finset (Fin n × Bool)) (width : J → ℕ)
    (c : MvPolynomial (Var n J) K) (hc : isCertificate clauses c)
    (j : J) (a : Point n)
    (hj : indicatorValue (K := K) (clauses j) a = 1)
    (hrest : ∀ j', j' ≠ j → indicatorValue (K := K) (clauses j') a = 0) :
    width j ≤ weightedSourceDegree width c := by
  let y : Var n J := .inl (.inr j)
  have hzero : MvPolynomial.eval
      (fun v => sourceZero (n := n) (J := J) (K := K) v a) c = 0 := by
    have h := congrFun hc.1 a
    simpa [eval₂_apply_at] using h
  have hone : MvPolynomial.eval
      (fun v => sourceSubstitution (K := K) clauses v a) c = 1 := by
    have h := congrFun hc.2 a
    simpa [eval₂_apply_at] using h
  have hmap : ∀ v, v ≠ y →
      sourceZero (n := n) (J := J) (K := K) v a =
        sourceSubstitution (K := K) clauses v a := by
    intro v hv
    cases v with
    | inr i => rfl
    | inl s =>
      cases s with
      | inl i => rfl
      | inr j' =>
        have hne : j' ≠ j := by
          intro h
          apply hv
          subst j'
          rfl
        simp [sourceZero, sourceSubstitution, clauseValue, hne, hrest j' hne]
  by_contra hnot
  have hdegree : weightedSourceDegree width c < width j := Nat.lt_of_not_ge hnot
  have hexp : ∀ m ∈ c.support, m y = 0 := by
    intro m hm
    by_contra hne
    have hy : y ∈ m.support := Finsupp.mem_support_iff.mpr hne
    have hmon := monomialWeight_ge width m y hy
    have hwt : variableWeight width y = width j := rfl
    have hdeg : monomialWeight width m ≤ weightedSourceDegree width c :=
      Finset.le_sup hm
    exact (Nat.not_lt_of_ge (hwt ▸ hmon.trans hdeg)) hdegree
  have heval := eval_eq_of_support_exponent_zero c y
    (fun v => sourceZero (n := n) (J := J) v a)
    (fun v => sourceSubstitution clauses v a) hmap hexp
  rw [hzero, hone] at heval
  exact zero_ne_one heval

theorem monomialWeight_le_degree {n : ℕ} {J K : Type} [Field K]
    (width : J → ℕ) (c : MvPolynomial (Var n J) K)
    (m : Var n J →₀ ℕ) (hm : m ∈ c.support) :
    monomialWeight width m ≤ weightedSourceDegree width c :=
  Finset.le_sup hm


theorem falsifyingPoint_violates {n : ℕ}
    (clause : Finset (Fin n × Bool)) (hform : wellFormed clause) :
    violates clause (falsifyingPoint clause) := by
  intro lit hmem
  rcases lit with ⟨i, b⟩
  cases b with
  | false =>
    have hpos : (i, true) ∉ clause := by
      intro hp
      exact hform i ⟨hp, hmem⟩
    simp [falsifyingPoint, hpos, hmem]
  | true =>
    simp [falsifyingPoint, hmem]

theorem indicatorValue_eq_one_of_violates {n : ℕ} {K : Type} [Field K]
    (clause : Finset (Fin n × Bool)) (a : Point n)
    (hviol : violates clause a) :
    indicatorValue (K := K) clause a = 1 := by
  unfold indicatorValue
  apply Finset.prod_eq_one
  intro lit hmem
  simp [hviol lit hmem]

theorem weightedDegree_lower_max {n : ℕ} {J K : Type}
    [Field K] [Fintype J] [DecidableEq J]
    (clauses : J → Finset (Fin n × Bool))
    (hform : ∀ j, wellFormed (clauses j))
    (hpart : exactViolationPartition clauses)
    (width : J → ℕ) (w : ℕ)
    (hattained : ∃ j, width j = w)
    (c : MvPolynomial (Var n J) K) (hc : isCertificate clauses c) :
    w ≤ weightedSourceDegree width c := by
  obtain ⟨j, hj⟩ := hattained
  let a := falsifyingPoint (clauses j)
  have hv : indicatorValue (K := K) (clauses j) a = 1 :=
    indicatorValue_eq_one_of_violates _ _ (falsifyingPoint_violates _ (hform j))
  obtain ⟨j₀, hviol₀, huniq⟩ := hpart a
  have heq : j₀ = j :=
    (huniq j (indicatorValue_eq_one_iff_violates (K := K) (clauses j) a |>.mp hv)).symm
  have hrest : ∀ j', j' ≠ j → indicatorValue (K := K) (clauses j') a = 0 := by
    intro j' hne
    apply (indicatorValue_eq_zero_iff_not_violates (K := K) (clauses j') a).mpr
    intro hviol'
    apply hne
    calc
      j' = j₀ := huniq j' hviol'
      _ = j := heq
  have hlow := certificateDegree_ge_clauseWidth clauses width c hc j a hv hrest
  exact hj ▸ hlow

theorem weightedSourceDegree_add_le {n : ℕ} {J K : Type} [Field K]
    (width : J → ℕ) (p q : MvPolynomial (Var n J) K) :
    weightedSourceDegree width (p + q) ≤
      max (weightedSourceDegree width p) (weightedSourceDegree width q) := by
  classical
  apply Finset.sup_le
  intro m hm
  have hmem := MvPolynomial.support_add (p := p) (q := q) hm
  rcases Finset.mem_union.mp hmem with hp | hq
  · exact (Finset.le_sup hp).trans (le_max_left _ _)
  · exact (Finset.le_sup hq).trans (le_max_right _ _)

theorem weightedSourceDegree_sum_le {n : ℕ} {J K : Type} [Field K]
    (width : J → ℕ) (s : Finset J)
    (f : J → MvPolynomial (Var n J) K) (w : ℕ)
    (h : ∀ j ∈ s, weightedSourceDegree width (f j) ≤ w) :
    weightedSourceDegree width (∑ j ∈ s, f j) ≤ w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weightedSourceDegree]
  | @insert j s hjs ih =>
    rw [Finset.sum_insert hjs]
    apply (weightedSourceDegree_add_le width _ _).trans
    apply max_le
    · exact h j (Finset.mem_insert_self j s)
    · apply ih
      intro i hi
      exact h i (Finset.mem_insert_of_mem hi)

theorem weightedSourceDegree_X_clause {n : ℕ} {J K : Type}
    [Field K] (width : J → ℕ) (j : J) :
    weightedSourceDegree width (X (.inl (.inr j)) : MvPolynomial (Var n J) K) =
      width j := by
  classical
  simp [weightedSourceDegree, MvPolynomial.support_X, monomialWeight,
    variableWeight]

theorem upperCertificate_degree_le {n : ℕ} {J K : Type}
    [Field K] [Fintype J]
    (width : J → ℕ) (w : ℕ) (hwidth : ∀ j, width j ≤ w) :
    weightedSourceDegree width (upperCertificate (n := n) (J := J) (K := K)) ≤ w := by
  rw [upperCertificate]
  apply weightedSourceDegree_sum_le width Finset.univ
  intro j hj
  rw [weightedSourceDegree_X_clause]
  exact hwidth j


theorem totalDegree_sum_le {n : ℕ} {J K : Type} [Field K]
    (s : Finset J) (f : J → MvPolynomial (Var n J) K) (w : ℕ)
    (h : ∀ j ∈ s, (f j).totalDegree ≤ w) :
    (∑ j ∈ s, f j).totalDegree ≤ w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hjs ih =>
    rw [Finset.sum_insert hjs]
    apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le
    · exact h j (Finset.mem_insert_self j s)
    · apply ih
      intro i hi
      exact h i (Finset.mem_insert_of_mem hi)

theorem upperCertificate_totalDegree_le_one {n : ℕ} {J K : Type}
    [Field K] [Fintype J] :
    (upperCertificate (n := n) (J := J) (K := K)).totalDegree ≤ 1 := by
  rw [upperCertificate]
  apply totalDegree_sum_le Finset.univ
  intro j hj
  simp

theorem everyCertificate_totalDegree_ge_one {n : ℕ} {J K : Type}
    [Field K] [Fintype J] (clauses : J → Finset (Fin n × Bool))
    (c : MvPolynomial (Var n J) K) (hc : isCertificate clauses c) :
    1 ≤ c.totalDegree := by
  by_contra hnot
  have hdegree : c.totalDegree = 0 := by omega
  have hcC := (MvPolynomial.totalDegree_eq_zero_iff_eq_C (p := c)).mp hdegree
  let a : Point n := fun _ => false
  have hzero := congrFun hc.1 a
  have hone := congrFun hc.2 a
  rw [eval₂_apply_at, hcC] at hzero
  rw [eval₂_apply_at, hcC] at hone
  simp at hzero hone
  exact zero_ne_one (hzero.symm.trans hone)

theorem sum_clauseIndicators_eq_one {n : ℕ} {J K : Type}
    [Field K] [Fintype J]
    (clauses : J → Finset (Fin n × Bool))
    (hform : ∀ j, wellFormed (clauses j))
    (hpart : exactViolationPartition clauses) :
    (∑ j : J, clauseIndicator (K := K) (clauses j)) = 1 := by
  classical
  let p : MvPolynomial (Fin n) K :=
    (∑ j : J, clauseIndicator (K := K) (clauses j)) - 1
  have hpdeg : ∀ i, MvPolynomial.degreeOf i p <
      ({0, 1} : Finset K).card := by
    intro i
    have hsum : MvPolynomial.degreeOf i
        (∑ j : J, clauseIndicator (K := K) (clauses j)) ≤ 1 := by
      calc
        _ ≤ Finset.univ.sup
            (fun j : J => MvPolynomial.degreeOf i (clauseIndicator (K := K) (clauses j))) :=
          MvPolynomial.degreeOf_sum_le i Finset.univ
            (fun j : J => clauseIndicator (K := K) (clauses j))
        _ ≤ 1 := Finset.sup_le fun j _ =>
          clauseIndicator_degreeOf_le_one (clauses j) (hform j) i
    have hsub : MvPolynomial.degreeOf i p ≤ 1 := by
      dsimp [p]
      exact (MvPolynomial.degreeOf_sub_le i _ _).trans (max_le hsum (by simp))
    have hcard : ({0, 1} : Finset K).card = 2 := by simp
    omega
  have hpeval : ∀ x : Fin n → K, (∀ i, x i ∈ ({0, 1} : Finset K)) →
      MvPolynomial.eval x p = 0 := by
    intro x hx
    let a : Point n := fun i => decide (x i = 1)
    have hbit : ∀ i, x i = bitValue (a i) := by
      intro i
      have hi := hx i
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with hi | hi
      · by_cases heq : x i = 1
        · simp [a, bitValue, heq]
        · simp [a, bitValue, heq, hi]
      · simp [a, bitValue, hi]
    obtain ⟨j, hj, huniq⟩ := hpart a
    have hsum : (∑ j' : J,
        MvPolynomial.eval x (clauseIndicator (K := K) (clauses j'))) = 1 := by
      have hjval : MvPolynomial.eval x (clauseIndicator (K := K) (clauses j)) = 1 := by
        rw [show x = (fun i => bitValue (a i)) from funext hbit]
        rw [← indicatorValue_eq_eval]
        exact (indicatorValue_eq_one_iff_violates (K := K) (clauses j) a).mpr hj
      have hrest : ∀ j', j' ≠ j →
          MvPolynomial.eval x (clauseIndicator (K := K) (clauses j')) = 0 := by
        intro j' hne
        have hnviol : ¬ violates (clauses j') a := by
          intro hv
          exact hne (huniq j' hv)
        have hz := (indicatorValue_eq_zero_iff_not_violates
          (K := K) (clauses j') a).mpr hnviol
        have hEval := (indicatorValue_eq_eval (K := K) (clauses j') a).symm.trans hz
        rw [← show x = (fun i => bitValue (a i)) from funext hbit] at hEval
        exact hEval
      rw [Finset.sum_eq_single j]
      · simpa [hjval]
      · intro j' hj' hne
        exact hrest j' hne
      · intro hjnot
        exact (hjnot (Finset.mem_univ j)).elim
    dsimp [p]
    simp only [MvPolynomial.eval_sub, MvPolynomial.eval_sum]
    rw [hsum]
    simp
  have hpzero := MvPolynomial.eq_zero_of_eval_zero_at_prod_finset
    p (fun _ : Fin n => ({0, 1} : Finset K)) hpdeg hpeval
  dsimp [p] at hpzero
  exact sub_eq_zero.mp hpzero

theorem upperCertificate_isStandardCertificate {n : ℕ} {J K : Type}
    [Field K] [Fintype J]
    (clauses : J → Finset (Fin n × Bool))
    (hform : ∀ j, wellFormed (clauses j))
    (hpart : exactViolationPartition clauses) :
    isStandardCertificate clauses (upperCertificate (n := n) (J := J) (K := K)) := by
  constructor
  · simp [isStandardCertificate, upperCertificate, formalSourceZero,
      MvPolynomial.eval₂_sum, MvPolynomial.eval₂_X]
  · rw [upperCertificate]
    simp only [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_X]
    simpa [formalSourceSubstitution] using
      sum_clauseIndicators_eq_one clauses hform hpart

theorem exactWeightedSourceDegree {n : ℕ} {J K : Type}
    [Field K] [Fintype J] [DecidableEq J]
    (clauses : J → Finset (Fin n × Bool))
    (hform : ∀ j, wellFormed (clauses j))
    (hpart : exactViolationPartition clauses)
    (w : ℕ)
    (hwidth : ∀ j, clauseWidth (clauses j) ≤ w)
    (hattained : ∃ j, clauseWidth (clauses j) = w) :
    (∃ c : MvPolynomial (Var n J) K,
      isStandardCertificate clauses c ∧
        weightedSourceDegree (fun j => clauseWidth (clauses j)) c ≤ w) ∧
    ∀ c : MvPolynomial (Var n J) K, isStandardCertificate clauses c →
      w ≤ weightedSourceDegree (fun j => clauseWidth (clauses j)) c := by
  constructor
  · refine ⟨upperCertificate (n := n) (J := J) (K := K), ?_, ?_⟩
    · exact upperCertificate_isStandardCertificate clauses hform hpart
    · exact upperCertificate_degree_le (fun j => clauseWidth (clauses j)) w hwidth
  · intro c hc
    exact weightedDegree_lower_max clauses hform hpart
      (fun j => clauseWidth (clauses j)) w hattained c
      (standardCertificate_implies_booleanCertificate clauses c hc)

theorem exactUnitSourceDegree {n : ℕ} {J K : Type}
    [Field K] [Fintype J]
    (clauses : J → Finset (Fin n × Bool))
    (hform : ∀ j, wellFormed (clauses j))
    (hpart : exactViolationPartition clauses) :
    (∃ c : MvPolynomial (Var n J) K,
      isStandardCertificate clauses c ∧ c.totalDegree ≤ 1) ∧
    ∀ c : MvPolynomial (Var n J) K, isStandardCertificate clauses c →
      1 ≤ c.totalDegree := by
  constructor
  · exact ⟨upperCertificate (n := n) (J := J) (K := K),
      upperCertificate_isStandardCertificate clauses hform hpart,
      upperCertificate_totalDegree_le_one⟩
  · intro c hc
    exact everyCertificate_totalDegree_ge_one clauses c
      (standardCertificate_implies_booleanCertificate clauses c hc)

theorem solution {n : ℕ} {J K : Type}
    [Field K] [Fintype J]
    (clauses : J → Finset (Fin n × Bool))
    (hform : ∀ j, wellFormed (clauses j))
    (hpart : exactViolationPartition clauses)
    (w : ℕ)
    (hwidth : ∀ j, clauseWidth (clauses j) ≤ w)
    (hattained : ∃ j, clauseWidth (clauses j) = w) :
    ((∃ c : MvPolynomial (Var n J) K,
        isStandardCertificate clauses c ∧
          weightedSourceDegree
            (fun j => (clauseIndicator (K := K) (clauses j)).totalDegree) c ≤ w) ∧
      ∀ c : MvPolynomial (Var n J) K, isStandardCertificate clauses c →
        w ≤ weightedSourceDegree
          (fun j => (clauseIndicator (K := K) (clauses j)).totalDegree) c) ∧
    ((∃ c : MvPolynomial (Var n J) K,
        isStandardCertificate clauses c ∧ c.totalDegree ≤ 1) ∧
      ∀ c : MvPolynomial (Var n J) K, isStandardCertificate clauses c →
        1 ≤ c.totalDegree) ∧
    (∀ j, (clauseIndicator (K := K) (clauses j)).totalDegree =
      clauseWidth (clauses j)) := by
  classical
  refine ⟨?_, exactUnitSourceDegree clauses hform hpart, ?_⟩
  · simpa [clauseIndicator_totalDegree_eq_card, clauseWidth] using
      (exactWeightedSourceDegree clauses hform hpart w hwidth hattained)
  · intro j
    exact clauseIndicator_totalDegree_eq_card (clauses j)

end P06C

theorem solution {n : ℕ} {J K : Type} [Field K] [Fintype J]
    (clauses : J → Finset (Fin n × Bool))
    (hform : ∀ j, P06C.wellFormed (clauses j))
    (hpart : P06C.exactViolationPartition clauses)
    (w : ℕ)
    (hwidth : ∀ j, P06C.clauseWidth (clauses j) ≤ w)
    (hattained : ∃ j, P06C.clauseWidth (clauses j) = w) :
    ((∃ c : MvPolynomial (P06C.Var n J) K,
        P06C.isStandardCertificate clauses c ∧
          P06C.weightedSourceDegree
            (fun j => (P06C.clauseIndicator (K := K) (clauses j)).totalDegree) c ≤ w) ∧
      ∀ c : MvPolynomial (P06C.Var n J) K, P06C.isStandardCertificate clauses c →
        w ≤ P06C.weightedSourceDegree
          (fun j => (P06C.clauseIndicator (K := K) (clauses j)).totalDegree) c) ∧
    ((∃ c : MvPolynomial (P06C.Var n J) K,
        P06C.isStandardCertificate clauses c ∧ c.totalDegree ≤ 1) ∧
      ∀ c : MvPolynomial (P06C.Var n J) K, P06C.isStandardCertificate clauses c →
        1 ≤ c.totalDegree) ∧
    (∀ j, (P06C.clauseIndicator (K := K) (clauses j)).totalDegree =
      P06C.clauseWidth (clauses j)) :=
  P06C.solution clauses hform hpart w hwidth hattained

#print axioms solution
#print axioms P06C.exactUnitSourceDegree

#print axioms P06C.exactWeightedSourceDegree

#print axioms P06C.solution
