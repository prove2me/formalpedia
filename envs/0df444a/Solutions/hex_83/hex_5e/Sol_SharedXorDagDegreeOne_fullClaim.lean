-- Prove2me | solution 1 for SharedXorDagDegreeOne.fullClaim
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T20:00:14.854202+00:00
-- url     : https://prove2.me/submissions/9d465132-2a6a-4251-9f50-02c50f81fc7e

import Definitions.hex_55.hex_ae.Def_T69P06SharedXor
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Dual.Lemmas
noncomputable section

namespace SharedXorDagDegreeOne
noncomputable def gateValue {n g : ℕ} (D : XorDag n g) (x : Fin n → F2)
    (i : Fin g) : F2 :=
  (if h : (D.left i).val < n then x ⟨(D.left i).val, h⟩
   else gateValue D x ⟨(D.left i).val - n, by omega⟩) +
  (if h : (D.right i).val < n then x ⟨(D.right i).val, h⟩
   else gateValue D x ⟨(D.right i).val - n, by omega⟩)
termination_by i.val
decreasing_by
  · have hleft : (D.left i).val < n + i.val := D.leftEarlier i
    omega
  · have hright : (D.right i).val < n + i.val := D.rightEarlier i
    omega

theorem gateValue_is_extension {n g : ℕ} (D : XorDag n g) (x : Fin n → F2) :
    D.GateExtension x (gateValue D x) := by
  intro i
  rw [gateValue]
  rfl

theorem gateExtension_unique {n g : ℕ} (D : XorDag n g) (x : Fin n → F2)
    (y z : Fin g → F2) (hy : D.GateExtension x y) (hz : D.GateExtension x z) :
    y = z := by
  have aux : ∀ k : ℕ, ∀ i : Fin g, i.val = k → y i = z i := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i hi
      have hw : ∀ p : NodeRef n g, p.val < n + i.val →
          XorDag.wireValue x y p = XorDag.wireValue x z p := by
        intro p hp
        unfold XorDag.wireValue
        split_ifs with hpinput
        · rfl
        · apply ih (p.val - n) (by omega) ⟨p.val - n, by omega⟩ rfl
      rw [hy i, hz i, hw (D.left i) (D.leftEarlier i),
        hw (D.right i) (D.rightEarlier i)]
  funext i
  exact aux i.val i rfl

theorem gateValue_hasUniqueExtension {n g : ℕ} (D : XorDag n g) :
    D.HasUniqueGateExtension := by
  intro x
  refine ⟨gateValue D x, gateValue_is_extension D x, ?_⟩
  intro y hy
  exact gateExtension_unique D x y (gateValue D x) hy (gateValue_is_extension D x)

#print axioms gateValue_hasUniqueExtension

private theorem f2_eq_zero_or_one (x : F2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl
private theorem f2_one_add_one : (1 : F2) + 1 = 0 := by
  change (2 : ZMod 2) = 0
  exact ZMod.natCast_self 2
theorem violationPolynomial_eval_assignment {v : ℕ} {ι : Type} [Fintype ι]
    {eqs : ι → AffineConstraint v} (j : ClauseIndex eqs) :
    MvPolynomial.eval j.assignment j.violationPolynomial = 1 := by
  classical
  rw [ClauseIndex.violationPolynomial, MvPolynomial.eval_prod]
  apply Finset.prod_eq_one
  intro i hi
  by_cases hc : (eqs j.owner).coeff i = 0
  · simp [hc]
  · rcases f2_eq_zero_or_one (j.assignment i) with h | h
    · simp [hc, h]
    · simp [hc, h]

/-- A clause indicator is one at every assignment agreeing on its support. -/
theorem violationPolynomial_eval_agree {v : ℕ} {ι : Type} [Fintype ι]
    {eqs : ι → AffineConstraint v} (j : ClauseIndex eqs)
    (x : Fin v → F2)
    (h : ∀ k, (eqs j.owner).coeff k ≠ 0 → x k = j.assignment k) :
    MvPolynomial.eval x j.violationPolynomial = 1 := by
  classical
  rw [ClauseIndex.violationPolynomial, MvPolynomial.eval_prod]
  apply Finset.prod_eq_one
  intro i hi
  by_cases hc : (eqs j.owner).coeff i = 0
  · simp [hc]
  · have hx := h i hc
    rcases f2_eq_zero_or_one (j.assignment i) with ha | ha
    · simp [hc, ha, hx]
    · simp [hc, ha, hx]

private theorem violation_eval_eq_if_agree {v : ℕ} {ι : Type} [Fintype ι]
    {eqs : ι → AffineConstraint v} (j : ClauseIndex eqs)
    (x : Fin v → F2) :
    MvPolynomial.eval x j.violationPolynomial =
      if ∀ k, (eqs j.owner).coeff k ≠ 0 → x k = j.assignment k then 1 else 0 := by
  classical
  by_cases hagree : ∀ k, (eqs j.owner).coeff k ≠ 0 → x k = j.assignment k
  · rw [if_pos hagree]
    exact violationPolynomial_eval_agree j x hagree
  · have hnot := hagree
    push Not at hagree
    obtain ⟨k, hcoeff, hneq⟩ := hagree
    rw [if_neg hnot, ClauseIndex.violationPolynomial, MvPolynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    by_cases hc : (eqs j.owner).coeff k = 0
    · exact (hcoeff hc).elim
    · rcases f2_eq_zero_or_one (j.assignment k) with ha | ha <;>
        rcases f2_eq_zero_or_one (x k) with hx | hx <;>
        simp_all [hc, f2_one_add_one]

private theorem affine_eval_eq_of_support_agree {v : ℕ}
    (q : AffineConstraint v) (x y : Fin v → F2)
    (h : ∀ k, q.coeff k ≠ 0 → x k = y k) :
    q.eval x = q.eval y := by
  unfold AffineConstraint.eval
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hc : q.coeff k = 0
  · simp [hc]
  · rw [h k hc]

private theorem exists_agreeing_clause_iff {v : ℕ} {ι : Type} [Fintype ι]
    {eqs : ι → AffineConstraint v} (owner : ι) (x : Fin v → F2) :
    (∃ j : ClauseIndex eqs, j.owner = owner ∧
      ∀ k, (eqs owner).coeff k ≠ 0 → x k = j.assignment k) ↔
      (eqs owner).eval x = 1 := by
  constructor
  · rintro ⟨j, howner, hagree⟩
    subst owner
    have heval := affine_eval_eq_of_support_agree (eqs j.owner) x j.assignment hagree
    rw [heval]
    exact j.violates
  · intro hx
    let a : Fin v → F2 := fun k =>
      if (eqs owner).coeff k = 0 then 0 else x k
    have ha : ∀ k, (eqs owner).coeff k ≠ 0 → x k = a k := by
      intro k hk
      simp [a, hk]
    have heval : (eqs owner).eval a = 1 :=
      (affine_eval_eq_of_support_agree (eqs owner) a x
        (fun k hk => (ha k hk).symm)).trans hx
    refine ⟨⟨owner, a, heval, ?_⟩, rfl, ha⟩
    intro k hk
    simp [a, hk]

private theorem agreeing_clause_unique {v : ℕ} {ι : Type} [Fintype ι]
    {eqs : ι → AffineConstraint v} (owner : ι) (x : Fin v → F2)
    (j₁ j₂ : ClauseIndex eqs)
    (ho₁ : j₁.owner = owner) (ho₂ : j₂.owner = owner)
    (ha₁ : ∀ k, (eqs owner).coeff k ≠ 0 → x k = j₁.assignment k)
    (ha₂ : ∀ k, (eqs owner).coeff k ≠ 0 → x k = j₂.assignment k) :
    j₁ = j₂ := by
  cases j₁ with
  | mk owner₁ assignment₁ violates₁ zero₁ =>
    cases j₂ with
    | mk owner₂ assignment₂ violates₂ zero₂ =>
      simp only at ho₁ ho₂
      subst owner₁
      subst owner₂
      have hassignment : assignment₁ = assignment₂ := by
        funext k
        by_cases hc : (eqs owner).coeff k = 0
        · exact (zero₁ k hc).trans (zero₂ k hc).symm
        · exact (ha₁ k hc).symm.trans (ha₂ k hc)
      subst assignment₂
      rfl

noncomputable def ownerClauseSum {v : ℕ} {ι : Type} [Fintype ι]
    {eqs : ι → AffineConstraint v} (owner : ι) : MvPolynomial (Fin v) F2 := by
  classical
  exact ∑ j ∈ (Finset.univ : Finset (ClauseIndex eqs)).filter
    (fun j => j.owner = owner), j.violationPolynomial

private theorem owner_clause_sum_eval {v : ℕ} {ι : Type} [Fintype ι]
    {eqs : ι → AffineConstraint v} (owner : ι) (x : Fin v → F2) :
    MvPolynomial.eval x (ownerClauseSum (eqs := eqs) owner) = (eqs owner).eval x := by
  classical
  unfold ownerClauseSum
  let clauses := (Finset.univ : Finset (ClauseIndex eqs)).filter
    (fun j => j.owner = owner)
  let P := fun j : ClauseIndex eqs =>
    ∀ k, (eqs owner).coeff k ≠ 0 → x k = j.assignment k
  simp only [map_sum]
  have hterms (j : ClauseIndex eqs) (hj : j ∈ clauses) :
      MvPolynomial.eval x j.violationPolynomial = if P j then 1 else 0 := by
    have ho : j.owner = owner := (Finset.mem_filter.mp hj).2
    simpa [P, ho] using violation_eval_eq_if_agree j x
  by_cases hq : (eqs owner).eval x = 1
  · obtain ⟨j₀, ho₀, ha₀⟩ := (exists_agreeing_clause_iff owner x).2 hq
    have hj₀ : j₀ ∈ clauses := by simp [clauses, ho₀]
    have hsum : ∑ j ∈ clauses, MvPolynomial.eval x j.violationPolynomial = 1 := by
      calc
        (∑ j ∈ clauses, MvPolynomial.eval x j.violationPolynomial) =
            ∑ j ∈ clauses, if j = j₀ then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [hterms j hj]
          by_cases hji : j = j₀
          · subst j
            simpa [P, ne_eq] using ha₀
          · have hnot : ¬ P j := by
              intro hp
              exact hji (agreeing_clause_unique owner x j j₀
                (by simpa [clauses] using hj) ho₀ hp ha₀)
            simp [hji, hnot]
        _ = 1 := by simp [hj₀]
    exact hsum.trans hq.symm
  · have hsum : ∑ j ∈ clauses, MvPolynomial.eval x j.violationPolynomial = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [hterms j hj]
      have hnot : ¬ P j := by
        intro hp
        have hq' := (exists_agreeing_clause_iff owner x).1
          ⟨j, by simpa [clauses] using hj, hp⟩
        exact hq hq'
      simp [hnot]
    have hqzero : (eqs owner).eval x = 0 :=
      (f2_eq_zero_or_one ((eqs owner).eval x)).resolve_right hq
    exact hsum.trans hqzero.symm

private theorem violation_factor_degree {v : ℕ} (q : AffineConstraint v)
    (a : Fin v → F2) (i k : Fin v) :
    MvPolynomial.degreeOf i
      (if q.coeff k = 0 then (1 : Poly v)
       else if a k = 1 then MvPolynomial.X k else 1 + MvPolynomial.X k) ≤
      if i = k then 1 else 0 := by
  by_cases hc : q.coeff k = 0
  · simp [hc]
  · by_cases ha : a k = 1
    · simp [hc, ha, MvPolynomial.degreeOf_X]
    · simp only [if_neg hc, if_neg ha]
      calc
        MvPolynomial.degreeOf i (1 + MvPolynomial.X k : Poly v) ≤
            max (MvPolynomial.degreeOf i 1) (MvPolynomial.degreeOf i (MvPolynomial.X k)) :=
          MvPolynomial.degreeOf_add_le i 1 (MvPolynomial.X k)
        _ = if i = k then 1 else 0 := by simp [MvPolynomial.degreeOf_X]

private theorem violationPolynomial_multilinear {v : ℕ} {ι : Type} [Fintype ι]
    {eqs : ι → AffineConstraint v} (j : ClauseIndex eqs) :
    j.violationPolynomial ∈ MvPolynomial.restrictDegree (Fin v) F2 1 := by
  classical
  apply (MvPolynomial.mem_restrictDegree (Fin v) j.violationPolynomial 1).2
  intro mon hmon i
  apply (MvPolynomial.degreeOf_le_iff.mp ?_) mon hmon
  calc
    MvPolynomial.degreeOf i j.violationPolynomial ≤
        ∑ k : Fin v, MvPolynomial.degreeOf i
          (if (eqs j.owner).coeff k = 0 then (1 : Poly v)
           else if j.assignment k = 1 then MvPolynomial.X k else 1 + MvPolynomial.X k) := by
      exact MvPolynomial.degreeOf_prod_le i Finset.univ _
    _ ≤ ∑ k : Fin v, if i = k then 1 else 0 := by
      apply Finset.sum_le_sum
      intro k hk
      exact violation_factor_degree (eqs j.owner) j.assignment i k
    _ = 1 := by simp

noncomputable def affinePolynomial {v : ℕ} (q : AffineConstraint v) : Poly v :=
  (∑ k, MvPolynomial.C (q.coeff k) * MvPolynomial.X k) +
    MvPolynomial.C q.constant

private theorem affinePolynomial_eval {v : ℕ} (q : AffineConstraint v)
    (x : Fin v → F2) :
    MvPolynomial.eval x (affinePolynomial q) = q.eval x := by
  simp [affinePolynomial, AffineConstraint.eval, map_sum, mul_comm]

private theorem affinePolynomial_multilinear {v : ℕ} (q : AffineConstraint v) :
    affinePolynomial q ∈ MvPolynomial.restrictDegree (Fin v) F2 1 := by
  have hone : (1 : Poly v) ∈ MvPolynomial.restrictDegree (Fin v) F2 1 := by
    apply (MvPolynomial.mem_restrictDegree (Fin v) (1 : Poly v) 1).2
    intro mon hmon i
    exact (MvPolynomial.degreeOf_le_iff.mp (by simp)) mon hmon
  have hx (k : Fin v) : (MvPolynomial.X k : Poly v) ∈
      MvPolynomial.restrictDegree (Fin v) F2 1 := by
    apply (MvPolynomial.mem_restrictDegree (Fin v) (MvPolynomial.X k : Poly v) 1).2
    intro mon hmon i
    apply (MvPolynomial.degreeOf_le_iff.mp ?_) mon hmon
    simp [MvPolynomial.degreeOf_X]
    split_ifs <;> omega
  have hsum : (∑ k, MvPolynomial.C (q.coeff k) * MvPolynomial.X k : Poly v) ∈
      MvPolynomial.restrictDegree (Fin v) F2 1 := by
    apply Submodule.sum_mem
    intro k hk
    simpa [MvPolynomial.smul_eq_C_mul] using
      (Submodule.smul_mem (MvPolynomial.restrictDegree (Fin v) F2 1)
        (q.coeff k) (hx k))
  have hconstant : (MvPolynomial.C q.constant : Poly v) ∈
      MvPolynomial.restrictDegree (Fin v) F2 1 := by
    simpa [MvPolynomial.smul_eq_C_mul] using
      (Submodule.smul_mem (MvPolynomial.restrictDegree (Fin v) F2 1)
        q.constant hone)
  exact Submodule.add_mem _ hsum hconstant

private theorem owner_clause_sum_eq_affine {v : ℕ} {ι : Type} [Fintype ι]
    {eqs : ι → AffineConstraint v} (owner : ι) :
    ownerClauseSum (eqs := eqs) owner = affinePolynomial (eqs owner) := by
  apply sub_eq_zero.mp
  apply MvPolynomial.eq_zero_of_eval_eq_zero (Fin v) F2
    (ownerClauseSum (eqs := eqs) owner - affinePolynomial (eqs owner))
  · intro x
    rw [map_sub, owner_clause_sum_eval, affinePolynomial_eval]
    exact sub_self _
  · have hsum : ownerClauseSum (eqs := eqs) owner ∈
      MvPolynomial.restrictDegree (Fin v) F2 1 := by
        classical
        unfold ownerClauseSum
        apply Submodule.sum_mem
        intro j hj
        exact violationPolynomial_multilinear j
    exact Submodule.sub_mem _ hsum (affinePolynomial_multilinear (eqs owner))

private abbrev Augmented (v : ℕ) := (Fin v → F2) × F2

private def augmentedRow {v : ℕ} (q : AffineConstraint v) : Augmented v :=
  (q.coeff, q.constant)

private def augmentedTarget (v : ℕ) : Augmented v := (0, 1)

private def augmentedBasis {v : ℕ} (k : Fin v) : Augmented v :=
  (Pi.single k 1, 0)

private def augmentedConstant {v : ℕ} : Augmented v := (0, 1)

private theorem linearMap_apply_augmented {v : ℕ}
    (f : Augmented v →ₗ[F2] F2) (a : Fin v → F2) (c : F2) :
    f (a, c) =
      (∑ k, a k * f (augmentedBasis k)) + c * f augmentedConstant := by
  have hsum : (∑ k, a k • augmentedBasis k : Augmented v) = (a, 0) := by
    apply Prod.ext
    · simp only [Prod.fst_sum]
      ext k
      simp [augmentedBasis, Pi.single_apply]
    · simp only [Prod.snd_sum]
      simp [augmentedBasis]
  have hdecomp : (a, c) =
      (∑ k, a k • augmentedBasis k) + c • augmentedConstant := by
    rw [hsum]
    simp [augmentedConstant]
  rw [hdecomp, map_add, map_sum]
  simp only [map_smulₛₗ]
  simp [augmentedBasis, augmentedConstant, smul_eq_mul]

private theorem exists_solution_of_augmented_not_mem {v : ℕ} {ι : Type}
    [Fintype ι] (eqs : ι → AffineConstraint v)
    (hnot : augmentedTarget v ∉
      Submodule.span F2 (Set.range fun i => augmentedRow (eqs i))) :
    ∃ x : Fin v → F2, ∀ i, (eqs i).eval x = 0 := by
  classical
  let p := Submodule.span F2 (Set.range fun i => augmentedRow (eqs i))
  obtain ⟨f, hf, hmap⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem hnot (by infer_instance)
  have hzero (i : ι) : f (augmentedRow (eqs i)) = 0 := by
    have hrow : augmentedRow (eqs i) ∈ p := Submodule.subset_span ⟨i, rfl⟩
    have hmem : f (augmentedRow (eqs i)) ∈ p.map f :=
      ⟨augmentedRow (eqs i), hrow, rfl⟩
    rw [hmap] at hmem
    simpa using hmem
  have hconst : f augmentedConstant = 1 := by
    have hne : f augmentedConstant ≠ 0 := by
      simpa [augmentedTarget, augmentedConstant] using hf
    rcases f2_eq_zero_or_one (f augmentedConstant) with hz | ho
    · exact (hne hz).elim
    · exact ho
  refine ⟨fun k => f (augmentedBasis k), ?_⟩
  intro i
  have hz := hzero i
  change f ((eqs i).coeff, (eqs i).constant) = 0 at hz
  rw [linearMap_apply_augmented] at hz
  simpa [AffineConstraint.eval, hconst, mul_comm] using hz

private theorem augmented_target_mem_span_of_inconsistent {v : ℕ} {ι : Type}
    [Fintype ι] (eqs : ι → AffineConstraint v)
    (hinc : Inconsistent eqs) :
    augmentedTarget v ∈
      Submodule.span F2 (Set.range fun i => augmentedRow (eqs i)) := by
  by_contra hnot
  obtain ⟨x, hx⟩ := exists_solution_of_augmented_not_mem eqs hnot
  exact hinc ⟨x, hx⟩


private theorem exists_affine_dependency {v : ℕ} {ι : Type} [Fintype ι]
    (eqs : ι → AffineConstraint v) (hinc : Inconsistent eqs) :
    ∃ weights : ι → F2,
      (∀ k, (∑ i, weights i * (eqs i).coeff k) = 0) ∧
      (∑ i, weights i * (eqs i).constant) = 1 := by
  obtain ⟨weights, hweights⟩ :=
    (Submodule.mem_span_range_iff_exists_fun F2).mp
      (augmented_target_mem_span_of_inconsistent eqs hinc)
  refine ⟨weights, ?_, ?_⟩
  · intro k
    have hk := congrArg (fun z : Augmented v => z.1 k) hweights
    simpa [augmentedTarget, augmentedRow, Prod.fst_sum, smul_eq_mul] using hk
  · have hc := congrArg (fun z : Augmented v => z.2) hweights
    simpa [augmentedTarget, augmentedRow, Prod.snd_sum, smul_eq_mul] using hc

private def clauseSumCircuit {v : ℕ} {ι : Type} [Fintype ι]
    {eqs : ι → AffineConstraint v} :
    List (ClauseIndex eqs) → Circuit (Fin v ⊕ ClauseIndex eqs)
  | [] => .zero
  | j :: js => .add (.variable (.inr j)) (clauseSumCircuit js)

private theorem clauseSumCircuit_size {v : ℕ} {ι : Type} [Fintype ι]
    {eqs : ι → AffineConstraint v} (js : List (ClauseIndex eqs)) :
    (clauseSumCircuit js).size = 2 * js.length + 1 := by
  induction js with
  | nil => simp [clauseSumCircuit, Circuit.size]
  | cons j js ih => simp [clauseSumCircuit, Circuit.size, ih]; omega

private theorem clauseSumCircuit_degree {v : ℕ} {ι : Type} [Fintype ι]
    {eqs : ι → AffineConstraint v} (js : List (ClauseIndex eqs)) :
    (clauseSumCircuit js).eval.totalDegree ≤ 1 := by
  induction js with
  | nil => simp [clauseSumCircuit, Circuit.eval]
  | cons j js ih =>
      calc
        (clauseSumCircuit (j :: js)).eval.totalDegree ≤
            max (MvPolynomial.X (.inr j) : MvPolynomial (Fin v ⊕ ClauseIndex eqs) F2).totalDegree
              (clauseSumCircuit js).eval.totalDegree :=
          MvPolynomial.totalDegree_add _ _
        _ ≤ 1 := max_le (by simp) ih

private theorem clauseSumCircuit_zero_substitution {v : ℕ} {ι : Type} [Fintype ι]
    {eqs : ι → AffineConstraint v} (js : List (ClauseIndex eqs)) :
    MvPolynomial.eval₂ MvPolynomial.C
      (zeroPlaceholderSubstitution (ι := ClauseIndex eqs)) (clauseSumCircuit js).eval = 0 := by
  induction js with
  | nil => simp [clauseSumCircuit, Circuit.eval]
  | cons j js ih =>
      simp [clauseSumCircuit, Circuit.eval, zeroPlaceholderSubstitution, ih]

private theorem clauseSumCircuit_actual_substitution {v : ℕ} {ι : Type} [Fintype ι]
    {eqs : ι → AffineConstraint v} (js : List (ClauseIndex eqs)) :
    MvPolynomial.eval₂ MvPolynomial.C
      (clauseSubstitution (eqs := eqs)) (clauseSumCircuit js).eval =
        (js.map fun j => j.violationPolynomial).sum := by
  induction js with
  | nil => simp [clauseSumCircuit, Circuit.eval]
  | cons j js ih =>
      simp [clauseSumCircuit, Circuit.eval, clauseSubstitution, ih]

private noncomputable def selectedClauseFinset {v : ℕ} {ι : Type} [Fintype ι]
    {eqs : ι → AffineConstraint v} (weights : ι → F2) :
    Finset (ClauseIndex eqs) :=
  Finset.univ.filter fun j => weights j.owner = 1

private noncomputable def selectedClauseList {v : ℕ} {ι : Type} [Fintype ι]
    {eqs : ι → AffineConstraint v} (weights : ι → F2) :
    List (ClauseIndex eqs) :=
  (selectedClauseFinset weights).toList

private theorem selectedClauseList_length_le_card {v : ℕ} {ι : Type} [Fintype ι]
    {eqs : ι → AffineConstraint v} (weights : ι → F2) :
    (selectedClauseList (eqs := eqs) weights).length ≤ Fintype.card (ClauseIndex eqs) := by
  calc
    (selectedClauseList (eqs := eqs) weights).length =
        (selectedClauseFinset (eqs := eqs) weights).card := by
          simp [selectedClauseList]
    _ ≤ (Finset.univ : Finset (ClauseIndex eqs)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    _ = Fintype.card (ClauseIndex eqs) := by simp

private theorem selectedClauseSum_eq_weighted_ownerSum {v : ℕ} {ι : Type}
    [Fintype ι] {eqs : ι → AffineConstraint v} (weights : ι → F2) :
    (∑ j ∈ selectedClauseFinset (eqs := eqs) weights, j.violationPolynomial) =
      ∑ i, weights i • ownerClauseSum (eqs := eqs) i := by
  classical
  unfold selectedClauseFinset
  rw [Finset.sum_filter]
  calc
    (∑ j ∈ (Finset.univ : Finset (ClauseIndex eqs)),
        if weights j.owner = 1 then j.violationPolynomial else 0) =
      ∑ i, ∑ j ∈ (Finset.univ : Finset (ClauseIndex eqs)).filter
        (fun j => j.owner = i),
        if weights j.owner = 1 then j.violationPolynomial else 0 := by
          simpa using
            (Finset.sum_fiberwise_eq_sum_filter
              (s := (Finset.univ : Finset (ClauseIndex eqs)))
              (t := (Finset.univ : Finset ι))
              (g := fun j => j.owner)
              (f := fun j => if weights j.owner = 1 then j.violationPolynomial else 0)).symm
    _ = ∑ i, weights i • ownerClauseSum (eqs := eqs) i := by
      apply Finset.sum_congr rfl
      intro i hi
      have hinner :
          (∑ j ∈ (Finset.univ : Finset (ClauseIndex eqs)).filter
              (fun j => j.owner = i),
              if weights j.owner = 1 then j.violationPolynomial else 0) =
            if weights i = 1 then ownerClauseSum (eqs := eqs) i else 0 := by
        by_cases hw : weights i = 1
        · rw [if_pos hw]
          unfold ownerClauseSum
          apply Finset.sum_congr rfl
          intro j hj
          simp [hw, (Finset.mem_filter.mp hj).2]
        · rw [if_neg hw]
          apply Finset.sum_eq_zero
          intro j hj
          simp [hw, (Finset.mem_filter.mp hj).2]
      rw [hinner]
      rcases f2_eq_zero_or_one (weights i) with hzero | hone
      · simp [hzero]
      · simp [hone]

private theorem selectedClauseList_sum {v : ℕ} {ι : Type} [Fintype ι]
    {eqs : ι → AffineConstraint v} (weights : ι → F2) :
    ((selectedClauseList (eqs := eqs) weights).map
      fun j => j.violationPolynomial).sum =
      ∑ j ∈ selectedClauseFinset (eqs := eqs) weights, j.violationPolynomial := by
  simp [selectedClauseList, selectedClauseFinset]

private theorem weighted_affine_sum_eq_one {v : ℕ} {ι : Type} [Fintype ι]
    (eqs : ι → AffineConstraint v) (weights : ι → F2)
    (hcoeff : ∀ k, (∑ i, weights i * (eqs i).coeff k) = 0)
    (hconstant : (∑ i, weights i * (eqs i).constant) = 1) :
    (∑ i, weights i • affinePolynomial (eqs i)) = 1 := by
  classical
  have hpoly (k : Fin v) :
      (∑ i, MvPolynomial.C (weights i) *
          (MvPolynomial.C ((eqs i).coeff k) * MvPolynomial.X k)) =
        MvPolynomial.C (∑ i, weights i * (eqs i).coeff k) *
          MvPolynomial.X k := by
    calc
      _ = ∑ i, MvPolynomial.C (weights i * (eqs i).coeff k) *
          MvPolynomial.X k := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [← mul_assoc, ← MvPolynomial.C_mul]
      _ = (∑ i, MvPolynomial.C (weights i * (eqs i).coeff k)) *
          MvPolynomial.X k := by rw [← Finset.sum_mul]
      _ = _ := by rw [← map_sum]
  have hconst :
      (∑ i, (MvPolynomial.C (weights i) : Poly v) *
        (MvPolynomial.C ((eqs i).constant) : Poly v)) =
        (MvPolynomial.C (∑ i, weights i * (eqs i).constant) : Poly v) := by
    calc
      _ = ∑ i, MvPolynomial.C (weights i * (eqs i).constant) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← MvPolynomial.C_mul]
      _ = _ := by rw [← map_sum]
  simp only [affinePolynomial, smul_add, Finset.sum_add_distrib, Finset.smul_sum,
    MvPolynomial.smul_eq_C_mul]
  rw [Finset.sum_comm]
  have houter :
      (∑ k, ∑ i, MvPolynomial.C (weights i) *
        (MvPolynomial.C ((eqs i).coeff k) * MvPolynomial.X k)) =
      ∑ k, MvPolynomial.C (∑ i, weights i * (eqs i).coeff k) *
        MvPolynomial.X k := by
    apply Finset.sum_congr rfl
    intro k hk
    exact hpoly k
  rw [houter, hconst]
  simp_rw [hcoeff, hconstant]
  simp

private theorem selectedClauseList_actual_sum_eq_one {v : ℕ} {ι : Type}
    [Fintype ι] {eqs : ι → AffineConstraint v} (weights : ι → F2)
    (hcoeff : ∀ k, (∑ i, weights i * (eqs i).coeff k) = 0)
    (hconstant : (∑ i, weights i * (eqs i).constant) = 1) :
    ((selectedClauseList (eqs := eqs) weights).map
      fun j => j.violationPolynomial).sum = 1 := by
  calc
    _ = ∑ j ∈ selectedClauseFinset (eqs := eqs) weights,
        j.violationPolynomial := selectedClauseList_sum weights
    _ = ∑ i, weights i • ownerClauseSum (eqs := eqs) i :=
      selectedClauseSum_eq_weighted_ownerSum weights
    _ = ∑ i, weights i • affinePolynomial (eqs i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [owner_clause_sum_eq_affine]
    _ = 1 := weighted_affine_sum_eq_one eqs weights hcoeff hconstant

private theorem degreeOneIPS_of_affine_dependency {v : ℕ} {ι : Type}
    [Fintype ι] {eqs : ι → AffineConstraint v} (weights : ι → F2)
    (hcoeff : ∀ k, (∑ i, weights i * (eqs i).coeff k) = 0)
    (hconstant : (∑ i, weights i * (eqs i).constant) = 1) :
    ∃ C : Circuit (Fin v ⊕ ClauseIndex eqs),
      IsIPSRefutation C ∧ C.eval.totalDegree ≤ 1 ∧
      C.size ≤ 2 * Fintype.card (ClauseIndex eqs) + 1 := by
  let js := selectedClauseList (eqs := eqs) weights
  let C := clauseSumCircuit js
  refine ⟨C, ?_, ?_, ?_⟩
  · constructor
    · exact clauseSumCircuit_zero_substitution js
    · rw [clauseSumCircuit_actual_substitution]
      exact selectedClauseList_actual_sum_eq_one weights hcoeff hconstant
  · exact clauseSumCircuit_degree js
  · rw [clauseSumCircuit_size]
    have hlen := selectedClauseList_length_le_card (eqs := eqs) weights
    dsimp [js] at hlen ⊢
    omega

theorem ips_refutation_of_inconsistent {v : ℕ} {ι : Type} [Fintype ι]
    (eqs : ι → AffineConstraint v) (hinc : Inconsistent eqs) :
    ∃ C : Circuit (Fin v ⊕ ClauseIndex eqs),
      IsIPSRefutation C ∧ C.eval.totalDegree ≤ 1 ∧
      C.size ≤ 2 * Fintype.card (ClauseIndex eqs) + 1 := by
  obtain ⟨weights, hcoeff, hconstant⟩ := exists_affine_dependency eqs hinc
  exact degreeOneIPS_of_affine_dependency weights hcoeff hconstant
#print axioms ips_refutation_of_inconsistent

#print axioms violationPolynomial_eval_assignment
#print axioms violationPolynomial_eval_agree
#print axioms owner_clause_sum_eval
#print axioms owner_clause_sum_eq_affine
#print axioms exists_affine_dependency
end SharedXorDagDegreeOne

theorem solution : SharedXorDagDegreeOne.FullClaim := by
  intro n g o D outputs
  refine ⟨SharedXorDagDegreeOne.gateValue_hasUniqueExtension D, ?_⟩
  intro h
  exact SharedXorDagDegreeOne.ips_refutation_of_inconsistent _ h

#print axioms solution
