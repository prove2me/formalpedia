-- Prove2me | solution 1 for P06DoubleCover.double_cover_intersection_correction
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T18:41:10.335683+00:00
-- url     : https://prove2.me/submissions/9bd65d9a-6f7f-4678-890b-ae534ec1ecd1

import Definitions.hex_bb.hex_f9.Def_T69P06DoubleCover
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

namespace P06DoubleCover

/-- Multilinear polynomials over `F₂` are determined by their Boolean evaluations.
The membership hypothesis is in the formal polynomial ring, not a Boolean quotient. -/
theorem eq_of_eval_eq_of_mem_restrictDegree {k : ℕ} (p q : Poly k)
    (hmem : p - q ∈ MvPolynomial.restrictDegree (Fin k) F2 1)
    (heval : ∀ v : Fin k → F2, MvPolynomial.eval v p = MvPolynomial.eval v q) :
    p = q := by
  apply sub_eq_zero.mp
  apply MvPolynomial.eq_zero_of_eval_eq_zero (Fin k) F2 (p - q)
  · intro v
    simp [heval v]
  · simpa [F2] using hmem

/-- A clause uses each variable at most once. -/
private def NoRepeated {k : ℕ} (clause : Finset (Literal k)) : Prop :=
  ∀ l₁ ∈ clause, ∀ l₂ ∈ clause, l₁.1 = l₂.1 → l₁ = l₂

private theorem degreeOf_falseLiteralPolynomial {k : ℕ} (i : Fin k)
    (lit : Literal k) :
    MvPolynomial.degreeOf i (falseLiteralPolynomial lit) ≤
      if i = lit.1 then 1 else 0 := by
  rcases lit with ⟨j, b⟩
  cases b with
  | false =>
      simp [falseLiteralPolynomial, MvPolynomial.degreeOf_X]
  | true =>
      simp only [falseLiteralPolynomial, ↓reduceIte]
      calc
        MvPolynomial.degreeOf i (1 + MvPolynomial.X j : Poly k) ≤
            max (MvPolynomial.degreeOf i 1) (MvPolynomial.degreeOf i (MvPolynomial.X j)) :=
          MvPolynomial.degreeOf_add_le i 1 (MvPolynomial.X j)
        _ = if i = j then 1 else 0 := by simp [MvPolynomial.degreeOf_X]

private theorem sameVariable_card_le_one {k : ℕ} (clause : Finset (Literal k))
    (hunique : NoRepeated clause) (i : Fin k) :
    (clause.filter fun lit => lit.1 = i).card ≤ 1 := by
  apply Finset.card_le_one_iff.mpr
  intro a b ha hb
  simp only [Finset.mem_filter] at ha hb
  exact hunique a ha.1 b hb.1 (ha.2.trans hb.2.symm)

private theorem clauseViolation_multilinear {k : ℕ} (clause : Finset (Literal k))
    (hunique : NoRepeated clause) :
    clauseViolation clause ∈ MvPolynomial.restrictDegree (Fin k) F2 1 := by
  classical
  rw [MvPolynomial.mem_restrictDegree]
  intro mon hmon i
  apply (MvPolynomial.degreeOf_le_iff.mp ?_) mon hmon
  calc
    MvPolynomial.degreeOf i (clauseViolation clause) ≤
        ∑ lit ∈ clause, MvPolynomial.degreeOf i (falseLiteralPolynomial lit) := by
          exact MvPolynomial.degreeOf_prod_le i clause falseLiteralPolynomial
    _ ≤ ∑ lit ∈ clause, if i = lit.1 then 1 else 0 := by
          exact Finset.sum_le_sum fun lit _ => degreeOf_falseLiteralPolynomial i lit
    _ = (clause.filter fun lit => lit.1 = i).card := by simp [eq_comm]
    _ ≤ 1 := sameVariable_card_le_one clause hunique i

private theorem compatible_union_NoRepeated {k : ℕ} (left right : Finset (Literal k))
    (hl : NoRepeated left) (hr : NoRepeated right) (hc : compatible left right) :
    NoRepeated (left ∪ right) := by
  intro a ha b hb heq
  rcases Finset.mem_union.mp ha with ha | ha <;>
    rcases Finset.mem_union.mp hb with hb | hb
  · exact hl a ha b hb heq
  · exact Prod.ext heq (hc a ha b hb heq)
  · exact Prod.ext heq (hc b hb a ha heq.symm).symm
  · exact hr a ha b hb heq

private theorem intersectionViolation_multilinear {k : ℕ}
    (left right : Finset (Literal k)) (hl : NoRepeated left) (hr : NoRepeated right) :
    intersectionViolation left right ∈ MvPolynomial.restrictDegree (Fin k) F2 1 := by
  classical
  unfold intersectionViolation
  split_ifs with hc
  · exact clauseViolation_multilinear (left ∪ right) (compatible_union_NoRepeated left right hl hr hc)
  · exact zero_mem _

private theorem multilinear_of_degree {k : ℕ} (p : Poly k)
    (h : ∀ i, MvPolynomial.degreeOf i p ≤ 1) :
    p ∈ MvPolynomial.restrictDegree (Fin k) F2 1 := by
  rw [MvPolynomial.mem_restrictDegree]
  intro mon hmon i
  exact (MvPolynomial.degreeOf_le_iff.mp (h i)) mon hmon

private theorem affineTarget_multilinear {k : ℕ} (constant : F2) (coeff : Fin k → F2) :
    affineTarget constant coeff ∈ MvPolynomial.restrictDegree (Fin k) F2 1 := by
  have hone : (1 : Poly k) ∈ MvPolynomial.restrictDegree (Fin k) F2 1 := by
    apply multilinear_of_degree
    intro i
    simp
  have hx (j : Fin k) : (MvPolynomial.X j : Poly k) ∈
      MvPolynomial.restrictDegree (Fin k) F2 1 := by
    apply multilinear_of_degree
    intro i
    simp only [MvPolynomial.degreeOf_X]
    split_ifs <;> omega
  unfold affineTarget
  apply Submodule.add_mem
  · simpa [MvPolynomial.smul_eq_C_mul] using
      (Submodule.smul_mem (MvPolynomial.restrictDegree (Fin k) F2 1) constant hone)
  · apply Submodule.sum_mem
    intro j _
    simpa [MvPolynomial.smul_eq_C_mul] using
      (Submodule.smul_mem (MvPolynomial.restrictDegree (Fin k) F2 1) (coeff j) (hx j))

private theorem correction_multilinear {k : ℕ} (clauses : Finset (Finset (Literal k)))
    (hNo : ∀ clause ∈ clauses, NoRepeated clause) :
    pairIntersectionCorrection clauses ∈ MvPolynomial.restrictDegree (Fin k) F2 1 := by
  classical
  unfold pairIntersectionCorrection
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  split_ifs
  · apply intersectionViolation_multilinear
    · apply hNo
      exact Finset.mem_toList.mp (List.get_mem clauses.toList i)
    · apply hNo
      exact Finset.mem_toList.mp (List.get_mem clauses.toList j)
  · exact zero_mem _

private theorem target_difference_multilinear {k : ℕ}
    (clauses : Finset (Finset (Literal k))) (hNo : ∀ clause ∈ clauses, NoRepeated clause)
    (constant : F2) (coeff : Fin k → F2) :
    affineTarget constant coeff -
      ((∑ clause ∈ clauses, clauseViolation clause) + pairIntersectionCorrection clauses) ∈
        MvPolynomial.restrictDegree (Fin k) F2 1 := by
  apply Submodule.sub_mem
  · exact affineTarget_multilinear constant coeff
  · apply Submodule.add_mem
    · apply Submodule.sum_mem
      intro clause hclause
      exact clauseViolation_multilinear clause (hNo clause hclause)
    · exact correction_multilinear clauses hNo

private def literalValue {k : ℕ} (a : Fin k → F2) (lit : Literal k) : F2 :=
  if lit.2 then 1 + a lit.1 else a lit.1

private theorem f2_cases (x : F2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left
    rfl
  · right
    rfl

private theorem eval_clause {k : ℕ} (a : Fin k → F2) (clause : Finset (Literal k)) :
    MvPolynomial.eval a (clauseViolation clause) = ∏ lit ∈ clause, literalValue a lit := by
  simp only [clauseViolation, map_prod]
  apply Finset.prod_congr rfl
  intro lit _
  cases h : lit.2 <;> simp [falseLiteralPolynomial, literalValue, h]

private theorem eval_clause_one_iff {k : ℕ} (a : Fin k → F2) (clause : Finset (Literal k)) :
    MvPolynomial.eval a (clauseViolation clause) = 1 ↔
      ∀ lit ∈ clause, literalValue a lit = 1 := by
  rw [eval_clause]
  constructor
  · intro hp lit hlit
    rcases f2_cases (literalValue a lit) with hz | ho
    · have hzero : (∏ lit ∈ clause, literalValue a lit) = 0 :=
        Finset.prod_eq_zero hlit hz
      rw [hzero] at hp
      exact (zero_ne_one hp).elim
    · exact ho
  · intro h
    exact Finset.prod_eq_one h

private theorem compatible_of_hits {k : ℕ} (a : Fin k → F2)
    (left right : Finset (Literal k))
    (hl : MvPolynomial.eval a (clauseViolation left) = 1)
    (hr : MvPolynomial.eval a (clauseViolation right) = 1) :
    compatible left right := by
  intro lit hlit r hrit heq
  have hleft := (eval_clause_one_iff a left).mp hl lit hlit
  have hright := (eval_clause_one_iff a right).mp hr r hrit
  rcases lit with ⟨i, b⟩
  rcases r with ⟨j, c⟩
  dsimp at heq
  subst j
  rcases f2_cases (a i) with hz | ho <;>
    cases b <;> cases c <;> simp_all [literalValue]

private theorem eval_intersection_one_iff {k : ℕ} (a : Fin k → F2)
    (left right : Finset (Literal k)) :
    MvPolynomial.eval a (intersectionViolation left right) = 1 ↔
      MvPolynomial.eval a (clauseViolation left) = 1 ∧
      MvPolynomial.eval a (clauseViolation right) = 1 := by
  classical
  by_cases hc : compatible left right
  · simp only [intersectionViolation, if_pos hc]
    change MvPolynomial.eval a (clauseViolation (left ∪ right)) = 1 ↔ _
    simp only [eval_clause_one_iff, Finset.mem_union]
    constructor
    · intro h
      exact ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩
    · rintro ⟨hl, hr⟩ x (hx | hx)
      · exact hl x hx
      · exact hr x hx
  · simp only [intersectionViolation, if_neg hc, map_zero, zero_ne_one, false_iff]
    rintro ⟨hl, hr⟩
    exact hc (compatible_of_hits a left right hl hr)

private theorem f2_eq_of_one_iff (x y : F2) (h : x = 1 ↔ y = 1) : x = y := by
  rcases f2_cases x with hx | hx <;> rcases f2_cases y with hy | hy <;>
    simp_all

private theorem f2_mul_one_iff (x y : F2) : x * y = 1 ↔ x = 1 ∧ y = 1 := by
  rcases f2_cases x with hx | hx <;> rcases f2_cases y with hy | hy <;>
    simp_all

private theorem eval_intersection {k : ℕ} (a : Fin k → F2)
    (left right : Finset (Literal k)) :
    MvPolynomial.eval a (intersectionViolation left right) =
      MvPolynomial.eval a (clauseViolation left) * MvPolynomial.eval a (clauseViolation right) := by
  apply f2_eq_of_one_iff
  rw [eval_intersection_one_iff, f2_mul_one_iff]
private def pointIndicator {n : ℕ} (i t : Fin n) : F2 := if t = i then 1 else 0

private theorem sum_pointIndicator {n : ℕ} (i : Fin n) :
    (∑ t : Fin n, pointIndicator i t) = 1 := by
  classical
  simp [pointIndicator]

private theorem single_pair_sum {n : ℕ} (i : Fin n) :
    (∑ a : Fin n, ∑ b : Fin n,
      if a.val < b.val then pointIndicator i a * pointIndicator i b else 0) = 0 := by
  classical
  have hterm (a b : Fin n) :
      (if a.val < b.val then pointIndicator i a * pointIndicator i b else 0) = 0 := by
    by_cases ha : a = i <;> by_cases hb : b = i <;> simp_all [pointIndicator]
  simp_rw [hterm]
  simp

private theorem double_pair_sum {n : ℕ} (i j : Fin n) (hij : i.val < j.val) :
    (∑ a : Fin n, ∑ b : Fin n,
      if a.val < b.val then
        (pointIndicator i a + pointIndicator j a) *
          (pointIndicator i b + pointIndicator j b) else 0) = 1 := by
  classical
  have hne : i ≠ j := by intro h; subst j; exact (Nat.lt_irrefl _) hij
  have hji : ¬ j.val < i.val := Nat.not_lt_of_ge (Nat.le_of_lt hij)
  have hterm (a b : Fin n) :
      (if a.val < b.val then
        (pointIndicator i a + pointIndicator j a) *
          (pointIndicator i b + pointIndicator j b) else 0) =
      if a = i then (if b = j then 1 else 0) else 0 := by
    by_cases ha : a = i <;> by_cases hb : a = j <;>
      by_cases hc : b = i <;> by_cases hd : b = j <;>
        simp_all [pointIndicator]
  simp_rw [hterm]
  simp

private theorem two_hit_inclusion_exclusion {n : ℕ} (b : Fin n → F2)
    (hNoThree : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      b i = 1 → b j = 1 → b k = 1 → False) :
    ((∑ i : Fin n, b i) +
      ∑ i : Fin n, ∑ j : Fin n, if i.val < j.val then b i * b j else 0) =
        if ∃ i, b i = 1 then 1 else 0 := by
  classical
  by_cases hex : ∃ i, b i = 1
  · obtain ⟨i, hi⟩ := hex
    by_cases hsecond : ∃ j, j ≠ i ∧ b j = 1
    · obtain ⟨j, hji, hj⟩ := hsecond
      have hvalues (t : Fin n) :
          b t = pointIndicator i t + pointIndicator j t := by
        by_cases hti : t = i
        · subst t
          simp [pointIndicator, hi, hji.symm]
        by_cases htj : t = j
        · subst t
          simp [pointIndicator, hj, hji]
        · have hz : b t = 0 := by
            rcases f2_cases (b t) with hz | ho
            · exact hz
            · exact (hNoThree i j t hji.symm (Ne.symm hti) (Ne.symm htj) hi hj ho).elim
          simp [pointIndicator, hti, htj, hz]
      have hsum : (∑ t : Fin n, b t) = 0 := by
        simp_rw [hvalues, Finset.sum_add_distrib, sum_pointIndicator]
        decide
      have hpair : (∑ a : Fin n, ∑ c : Fin n,
          if a.val < c.val then b a * b c else 0) = 1 := by
        simp_rw [hvalues]
        rcases lt_or_gt_of_ne hji with hji' | hij'
        · simpa [add_comm] using double_pair_sum j i hji'
        · exact double_pair_sum i j hij'
      rw [hsum, hpair, if_pos ⟨i, hi⟩]
      simp
    · have hvalues (t : Fin n) : b t = pointIndicator i t := by
        by_cases hti : t = i
        · subst t; simp [pointIndicator, hi]
        · have hz : b t = 0 := by
            rcases f2_cases (b t) with hz | ho
            · exact hz
            · exact (hsecond ⟨t, hti, ho⟩).elim
          simp [pointIndicator, hti, hz]
      have hsum : (∑ t : Fin n, b t) = 1 := by
        simp_rw [hvalues, sum_pointIndicator]
      have hpair : (∑ a : Fin n, ∑ c : Fin n,
          if a.val < c.val then b a * b c else 0) = 0 := by
        simp_rw [hvalues]
        exact single_pair_sum i
      rw [hsum, hpair, if_pos ⟨i, hi⟩]
      simp
  · have hz (t : Fin n) : b t = 0 := by
      rcases f2_cases (b t) with hz | ho
      · exact hz
      · exact (hex ⟨t, ho⟩).elim
    simp [hex, hz]

private noncomputable def clauseIndexEquiv {k : ℕ} (clauses : Finset (Finset (Literal k))) :
    Fin clauses.toList.length ≃ {clause // clause ∈ clauses} := by
  classical
  refine Equiv.ofBijective
    (fun i => ⟨clauses.toList.get i, Finset.mem_toList.mp (List.get_mem clauses.toList i)⟩) ?_
  constructor
  · intro i j h
    apply clauses.nodup_toList.injective_get
    exact congrArg Subtype.val h
  · intro clause
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr clause.2)
    exact ⟨i, Subtype.ext hi⟩

private theorem clause_indexed_sum {k : ℕ} (clauses : Finset (Finset (Literal k)))
    (f : Finset (Literal k) → F2) :
    (∑ clause ∈ clauses, f clause) =
      ∑ i : Fin clauses.toList.length, f (clauses.toList.get i) := by
  classical
  calc
    (∑ clause ∈ clauses, f clause) =
        ∑ clause : {clause // clause ∈ clauses}, f clause.1 := by
          rw [Finset.sum_coe_sort]
    _ = ∑ i : Fin clauses.toList.length, f ((clauseIndexEquiv clauses) i).1 :=
      ((clauseIndexEquiv clauses).sum_comp (fun clause => f clause.1)).symm
    _ = ∑ i : Fin clauses.toList.length, f (clauses.toList.get i) := rfl

private theorem eval_double_cover {k : ℕ} (clauses : Finset (Finset (Literal k)))
    (constant : F2) (coeff : Fin k → F2) (hcover : IsDoubleCover clauses constant coeff)
    (a : Fin k → F2) :
    MvPolynomial.eval a (affineTarget constant coeff) =
      MvPolynomial.eval a
        ((∑ clause ∈ clauses, clauseViolation clause) + pairIntersectionCorrection clauses) := by
  classical
  let b : Fin clauses.toList.length → F2 :=
    fun i => MvPolynomial.eval a (clauseViolation (clauses.toList.get i))
  have hget (i : Fin clauses.toList.length) : clauses.toList.get i ∈ clauses :=
    Finset.mem_toList.mp (List.get_mem clauses.toList i)
  have hinj : Function.Injective clauses.toList.get := clauses.nodup_toList.injective_get
  have hNoThree : ∀ i j t, i ≠ j → i ≠ t → j ≠ t →
      b i = 1 → b j = 1 → b t = 1 → False := by
    intro i j t hij hit hjt hi hj ht
    exact hcover.2 a (clauses.toList.get i) (clauses.toList.get j) (clauses.toList.get t)
      (hget i) (hget j) (hget t)
      (fun he => hij (hinj he)) (fun he => hit (hinj he)) (fun he => hjt (hinj he))
      hi hj ht
  have hcount := two_hit_inclusion_exclusion b hNoThree
  have hhit : (∃ i, b i = 1) ↔ ∃ clause ∈ clauses,
      MvPolynomial.eval a (clauseViolation clause) = 1 := by
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨clauses.toList.get i, hget i, hi⟩
    · rintro ⟨clause, hc, hv⟩
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hc)
      refine ⟨i, ?_⟩
      change MvPolynomial.eval a (clauseViolation (clauses.toList.get i)) = 1
      rw [hi]
      exact hv
  have htarget : MvPolynomial.eval a (affineTarget constant coeff) =
      if ∃ i, b i = 1 then 1 else 0 := by
    by_cases hhas : ∃ i, b i = 1
    · have hone := (hcover.1 a).2 (hhit.1 hhas)
      simp [hhas, hone]
    · have hzero : MvPolynomial.eval a (affineTarget constant coeff) = 0 := by
        rcases f2_cases (MvPolynomial.eval a (affineTarget constant coeff)) with hz | ho
        · exact hz
        · exact (hhas (hhit.2 ((hcover.1 a).1 ho))).elim
      simp [hhas, hzero]
  have hsingle :
      MvPolynomial.eval a (∑ clause ∈ clauses, clauseViolation clause) =
        ∑ i : Fin clauses.toList.length, b i := by
    simp only [map_sum]
    exact clause_indexed_sum clauses (fun clause => MvPolynomial.eval a (clauseViolation clause))
  have hpair :
      MvPolynomial.eval a (pairIntersectionCorrection clauses) =
        ∑ i : Fin clauses.toList.length, ∑ j : Fin clauses.toList.length,
          if i.val < j.val then b i * b j else 0 := by
    unfold pairIntersectionCorrection
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i.val < j.val <;> simp [hij, eval_intersection, b]
  calc
    MvPolynomial.eval a (affineTarget constant coeff) =
        (if ∃ i, b i = 1 then 1 else 0) := htarget
    _ = (∑ i : Fin clauses.toList.length, b i) +
        ∑ i : Fin clauses.toList.length, ∑ j : Fin clauses.toList.length,
          if i.val < j.val then b i * b j else 0 := hcount.symm
    _ = MvPolynomial.eval a
        ((∑ clause ∈ clauses, clauseViolation clause) + pairIntersectionCorrection clauses) := by
      rw [map_add, hsingle, hpair]

theorem double_cover_proof {k : ℕ}
    (clauses : Finset (Finset (Literal k)))
    (hNoRepeated : ∀ clause ∈ clauses, ∀ l₁ ∈ clause, ∀ l₂ ∈ clause,
      l₁.1 = l₂.1 → l₁ = l₂)
    (constant : F2) (coeff : Fin k → F2) (hCover : IsDoubleCover clauses constant coeff) :
    affineTarget constant coeff =
      (∑ clause ∈ clauses, clauseViolation clause) + pairIntersectionCorrection clauses := by
  apply eq_of_eval_eq_of_mem_restrictDegree
  · exact target_difference_multilinear clauses hNoRepeated constant coeff
  · intro a
    exact eval_double_cover clauses constant coeff hCover a

end P06DoubleCover

theorem solution {k : ℕ} (clauses : Finset (Finset (Fin k × Bool)))
    (hNoRepeated : ∀ clause ∈ clauses, ∀ l₁ ∈ clause, ∀ l₂ ∈ clause,
      l₁.1 = l₂.1 → l₁ = l₂)
    (constant : P06DoubleCover.F2) (coeff : Fin k → P06DoubleCover.F2)
    (hCover : P06DoubleCover.IsDoubleCover clauses constant coeff) :
    P06DoubleCover.affineTarget constant coeff =
      (∑ clause ∈ clauses, P06DoubleCover.clauseViolation clause) +
        P06DoubleCover.pairIntersectionCorrection clauses :=
  P06DoubleCover.double_cover_proof clauses hNoRepeated constant coeff hCover

#print axioms solution
