-- Prove2me | solution 1 for P06LocalCover.local_cover_iff
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T18:53:14.515701+00:00
-- url     : https://prove2.me/submissions/672a9a03-5944-478c-b2bf-5ba7dc499de2

import Definitions.hex_29.hex_92.Def_T69P06LocalCover
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

namespace P06LocalCover

private theorem eq_of_eval_eq_of_mem_restrictDegree {k : ℕ} (p q : Poly k)
    (hmem : p - q ∈ MvPolynomial.restrictDegree (Fin k) F2 1)
    (heval : ∀ v : Fin k → F2, MvPolynomial.eval v p = MvPolynomial.eval v q) :
    p = q := by
  apply sub_eq_zero.mp
  apply MvPolynomial.eq_zero_of_eval_eq_zero (Fin k) F2 (p - q)
  · intro v
    simp [heval v]
  · simpa [F2] using hmem

private def NoRepeated {k : ℕ} (clause : Finset (Literal k)) : Prop :=
  ∀ l₁ ∈ clause, ∀ l₂ ∈ clause, l₁.1 = l₂.1 → l₁ = l₂

private theorem degreeOf_falseLiteralPolynomial {k : ℕ} (i : Fin k)
    (lit : Literal k) :
    MvPolynomial.degreeOf i (falseLiteralPolynomial lit) ≤
      if i = lit.1 then 1 else 0 := by
  rcases lit with ⟨j, b⟩
  cases b with
  | false => simp [falseLiteralPolynomial, MvPolynomial.degreeOf_X]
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

private def literalValue {k : ℕ} (a : Fin k → F2) (lit : Literal k) : F2 :=
  if lit.2 then 1 + a lit.1 else a lit.1

private theorem f2_cases (x : F2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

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
    · have hzero : (∏ lit ∈ clause, literalValue a lit) = 0 := Finset.prod_eq_zero hlit hz
      rw [hzero] at hp
      exact (zero_ne_one hp).elim
    · exact ho
  · exact Finset.prod_eq_one

private noncomputable def pointClause {k : ℕ} (a : Fin k → F2) : Finset (Literal k) :=
  Finset.univ.image (fun i => (i, decide (a i = 0)))

private theorem pointClause_noRepeated {k : ℕ} (a : Fin k → F2) :
    NoRepeated (pointClause a) := by
  intro l₁ h₁ l₂ h₂ heq
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h₁
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h₂
  simp only at heq
  subst j
  rfl

private theorem eval_point_one_iff {k : ℕ} (a v : Fin k → F2) :
    MvPolynomial.eval v (clauseViolation (pointClause a)) = 1 ↔ v = a := by
  rw [eval_clause_one_iff]
  constructor
  · intro h
    funext i
    have hi := h (i, decide (a i = 0)) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    rcases f2_cases (a i) with ha | ha <;> rcases f2_cases (v i) with hv | hv <;>
      simp_all [literalValue]
  · intro h
    subst v
    intro lit hlit
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hlit
    rcases f2_cases (a i) with ha | ha <;> simp [literalValue, ha]

private theorem f2_eq_of_one_iff (x y : F2) (h : x = 1 ↔ y = 1) : x = y := by
  rcases f2_cases x with hx | hx <;> rcases f2_cases y with hy | hy <;> simp_all

private theorem eval_point {k : ℕ} (a v : Fin k → F2) :
    MvPolynomial.eval v (clauseViolation (pointClause a)) = if v = a then 1 else 0 := by
  apply f2_eq_of_one_iff
  simp [eval_point_one_iff]

private theorem clause_subset_pointClause {k : ℕ} (a : Fin k → F2)
    (clause : Finset (Literal k)) (h : MvPolynomial.eval a (clauseViolation clause) = 1) :
    clause ⊆ pointClause a := by
  intro lit hlit
  have hv := (eval_clause_one_iff a clause).mp h lit hlit
  rcases lit with ⟨i, b⟩
  have hb : b = decide (a i = 0) := by
    rcases f2_cases (a i) with ha | ha <;> cases b <;> simp_all [literalValue]
  rw [hb]
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

private theorem pointClause_factor {k : ℕ} (a : Fin k → F2)
    (clause : Finset (Literal k)) (h : MvPolynomial.eval a (clauseViolation clause) = 1) :
    clauseViolation (pointClause a) =
      (∏ lit ∈ pointClause a \ clause, falseLiteralPolynomial lit) * clauseViolation clause := by
  classical
  unfold clauseViolation
  exact (Finset.prod_sdiff (clause_subset_pointClause a clause h)).symm

private theorem affine_as_points {k : ℕ} (constant : F2) (coeff : Fin k → F2) :
    affineTarget constant coeff =
      ∑ a ∈ (Finset.univ : Finset (Fin k → F2)).filter
        (fun a => MvPolynomial.eval a (affineTarget constant coeff) = 1),
          clauseViolation (pointClause a) := by
  classical
  apply eq_of_eval_eq_of_mem_restrictDegree
  · apply Submodule.sub_mem
    · exact affineTarget_multilinear constant coeff
    · apply Submodule.sum_mem
      intro a _
      exact clauseViolation_multilinear (pointClause a) (pointClause_noRepeated a)
  · intro v
    simp only [map_sum, eval_point, Finset.sum_ite_eq]
    rcases f2_cases (MvPolynomial.eval v (affineTarget constant coeff)) with hz | ho
    · simp [hz]
    · simp [ho]

private theorem cover_implies_generate {k : ℕ} (clauses : Finset (Finset (Literal k)))
    (constant : F2) (coeff : Fin k → F2)
    (hcover : coversTargetViolations clauses constant coeff) :
    generatedByClauses clauses constant coeff := by
  classical
  let active : Finset (Fin k → F2) := Finset.univ.filter
    (fun a => MvPolynomial.eval a (affineTarget constant coeff) = 1)
  let selected (a : Fin k → F2) : Finset (Literal k) :=
    if h : MvPolynomial.eval a (affineTarget constant coeff) = 1
      then Classical.choose (hcover a h) else ∅
  have hselected (a : Fin k → F2) (ha : a ∈ active) :
      selected a ∈ clauses ∧ MvPolynomial.eval a (clauseViolation (selected a)) = 1 := by
    have hv : MvPolynomial.eval a (affineTarget constant coeff) = 1 :=
      (Finset.mem_filter.mp ha).2
    simpa [selected, hv] using (Classical.choose_spec (hcover a hv))
  let quotient (a : Fin k → F2) : Poly k :=
    ∏ lit ∈ pointClause a \ selected a, falseLiteralPolynomial lit
  let weights (clause : Finset (Literal k)) : Poly k :=
    ∑ a ∈ active, if selected a = clause then quotient a else 0
  refine ⟨weights, ?_⟩
  calc
    affineTarget constant coeff = ∑ a ∈ active, clauseViolation (pointClause a) := by
      exact affine_as_points constant coeff
    _ = ∑ a ∈ active, quotient a * clauseViolation (selected a) := by
      apply Finset.sum_congr rfl
      intro a ha
      exact pointClause_factor a (selected a) (hselected a ha).2
    _ = ∑ clause ∈ clauses, weights clause * clauseViolation clause := by
      dsimp only [weights]
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      symm
      calc
        (∑ clause ∈ clauses,
            (if selected a = clause then quotient a else 0) * clauseViolation clause) =
            if selected a ∈ clauses then quotient a * clauseViolation (selected a) else 0 := by
              simp only [ite_mul, zero_mul, Finset.sum_ite_eq]
        _ = quotient a * clauseViolation (selected a) := by simp [(hselected a ha).1]

private theorem generate_implies_cover {k : ℕ} (clauses : Finset (Finset (Literal k)))
    (constant : F2) (coeff : Fin k → F2)
    (hgen : generatedByClauses clauses constant coeff) :
    coversTargetViolations clauses constant coeff := by
  classical
  obtain ⟨weights, hidentity⟩ := hgen
  intro assignment htarget
  by_contra hnone
  have hzero (clause : Finset (Literal k)) (hc : clause ∈ clauses) :
      MvPolynomial.eval assignment (clauseViolation clause) = 0 := by
    rcases f2_cases (MvPolynomial.eval assignment (clauseViolation clause)) with hz | ho
    · exact hz
    · exact (hnone ⟨clause, hc, ho⟩).elim
  have heval := congrArg (MvPolynomial.eval assignment) hidentity
  simp only [map_sum, map_mul] at heval
  have hsum : (∑ clause ∈ clauses,
      MvPolynomial.eval assignment (weights clause) *
        MvPolynomial.eval assignment (clauseViolation clause)) = 0 := by
    apply Finset.sum_eq_zero
    intro clause hc
    rw [hzero clause hc, mul_zero]
  rw [hsum, htarget] at heval
  exact one_ne_zero heval

theorem local_cover_proof {k : ℕ} (clauses : Finset (Finset (Literal k)))
    (_hNoRepeat : noRepeatedVariables clauses) (constant : F2) (coeff : Fin k → F2) :
    generatedByClauses clauses constant coeff ↔
      coversTargetViolations clauses constant coeff := by
  constructor
  · exact generate_implies_cover clauses constant coeff
  · exact cover_implies_generate clauses constant coeff

end P06LocalCover

theorem solution {k : ℕ} (clauses : Finset (Finset (Fin k × Bool)))
    (hNoRepeat : P06LocalCover.noRepeatedVariables clauses)
    (constant : P06LocalCover.F2) (coeff : Fin k → P06LocalCover.F2) :
    P06LocalCover.generatedByClauses clauses constant coeff ↔
      P06LocalCover.coversTargetViolations clauses constant coeff :=
  P06LocalCover.local_cover_proof clauses hNoRepeat constant coeff

#print axioms solution
