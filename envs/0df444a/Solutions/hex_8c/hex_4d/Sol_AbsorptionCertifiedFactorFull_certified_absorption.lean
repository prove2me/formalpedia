-- Prove2me | solution 1 for AbsorptionCertifiedFactorFull.certified_absorption
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T19:02:37.230156+00:00
-- url     : https://prove2.me/submissions/bc9c8c8b-b834-45bc-b6d4-f654587e9646

import Definitions.hex_e0.hex_54.Def_AbsorptionCertifiedFactorFull
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace AbsorptionCertifiedFactorFull

private theorem tree_degree_support {n : ℕ} (t : Tree n) (h : t.disjoint) :
    t.poly.totalDegree ≤ t.support.card := by
  induction t with
  | leaf i => simp [Tree.poly, Tree.support]
  | and l r ihl ihr =>
      have hl := ihl h.1
      have hr := ihr h.2.1
      have hc := Finset.card_union_of_disjoint h.2.2
      simp only [Tree.poly, Tree.support, hc]
      exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add hl hr)
  | or l r ihl ihr =>
      have hl := ihl h.1
      have hr := ihr h.2.1
      have hc := Finset.card_union_of_disjoint h.2.2
      simp only [Tree.poly, Tree.support, hc]
      have hm : (l.poly * r.poly).totalDegree ≤ l.support.card + r.support.card :=
        le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add hl hr)
      have ha : (l.poly + r.poly).totalDegree ≤ l.support.card + r.support.card := by
        apply le_trans (MvPolynomial.totalDegree_add _ _)
        omega
      exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le ha hm)

private theorem tree_degree_le_n {n : ℕ} (t : Tree n) (h : t.disjoint) :
    t.poly.totalDegree ≤ n := by
  calc
    t.poly.totalDegree ≤ t.support.card := tree_degree_support t h
    _ ≤ Fintype.card (Fin n) := Finset.card_le_univ _
    _ = n := Fintype.card_fin n

private theorem eval_tree_one {n : ℕ} (t : Tree n) :
    MvPolynomial.eval (fun _ : Fin n => (1 : F2)) t.poly = 1 := by
  induction t with
  | leaf i => simp [Tree.poly]
  | and l r ihl ihr => simp [Tree.poly, ihl, ihr]
  | or l r ihl ihr =>
      have htwo : (1 : F2) + 1 = 0 := by decide
      simp only [Tree.poly, map_add, map_mul, ihl, ihr, one_mul, htwo, zero_add]

private theorem eval_tree_zero {n : ℕ} (t : Tree n) :
    MvPolynomial.eval (fun _ : Fin n => (0 : F2)) t.poly = 0 := by
  induction t with
  | leaf i => simp [Tree.poly]
  | and l r ihl ihr => simp only [Tree.poly, map_mul, ihl, ihr, zero_mul]
  | or l r ihl ihr => simp only [Tree.poly, map_add, map_mul, ihl, ihr, zero_mul, zero_add]

private theorem tree_poly_ne_zero {n : ℕ} (t : Tree n) : t.poly ≠ 0 := by
  intro h
  have he := eval_tree_one t
  rw [h, map_zero] at he
  exact zero_ne_one he

private theorem one_add_tree_poly_ne_zero {n : ℕ} (t : Tree n) : 1 + t.poly ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval (fun _ : Fin n => (0 : F2))) h
  exact one_ne_zero (by simpa only [map_add, map_one, map_zero, eval_tree_zero, add_zero] using he)

private theorem subtree_disjoint {n : ℕ} (path : List Bool) (t p : Tree n)
    (ht : t.disjoint) (hp : t.subtree path = some p) : p.disjoint := by
  induction path generalizing t with
  | nil =>
      simp [Tree.subtree] at hp
      subst p
      exact ht
  | cons b path ih =>
      cases t with
      | leaf i => simp [Tree.subtree] at hp
      | and l r =>
          cases b <;> simp only [Tree.subtree, Bool.false_eq_true, if_false, if_true] at hp
          · exact ih l ht.1 hp
          · exact ih r ht.2.1 hp
      | or l r =>
          cases b <;> simp only [Tree.subtree, Bool.false_eq_true, if_false, if_true] at hp
          · exact ih l ht.1 hp
          · exact ih r ht.2.1 hp
private theorem and_witness {n : ℕ} (path : List Bool) :
    ∀ (t p : Tree n), t.onlyAnd → t.subtree path = some p →
      ∃ witness, t.andWitness path = some witness ∧
        t.poly = p.poly * witness.poly ∧ witness.addedGates ≤ 2 * path.length + 1 := by
  induction path with
  | nil =>
      intro t p _ hp
      simp [Tree.subtree] at hp
      subst p
      refine ⟨.one, ?_⟩
      simp [Tree.andWitness, WitnessExpr.poly, WitnessExpr.addedGates]
  | cons b path ih =>
      intro t p ht hp
      cases t with
      | leaf i => simp [Tree.subtree] at hp
      | or l r => simp [Tree.onlyAnd] at ht
      | and l r =>
          change l.onlyAnd ∧ r.onlyAnd at ht
          cases b with
          | false =>
              simp only [Tree.subtree, Bool.false_eq_true, if_false] at hp
              obtain ⟨w, hw, heq, hcost⟩ := ih l p ht.1 hp
              refine ⟨.mul w (.atom r.poly), ?_, ?_, ?_⟩
              · simp [Tree.andWitness, hw]
              · simp only [Tree.poly, WitnessExpr.poly]
                rw [heq]
                ring
              · simp only [WitnessExpr.addedGates, List.length_cons]
                omega
          | true =>
              simp only [Tree.subtree, if_true] at hp
              obtain ⟨w, hw, heq, hcost⟩ := ih r p ht.2 hp
              refine ⟨.mul w (.atom l.poly), ?_, ?_, ?_⟩
              · simp [Tree.andWitness, hw]
              · simp only [Tree.poly, WitnessExpr.poly]
                rw [heq]
                ring
              · simp only [WitnessExpr.addedGates, List.length_cons]
                omega

private theorem or_witness {n : ℕ} (path : List Bool) :
    ∀ (t p : Tree n), t.onlyOr → t.subtree path = some p →
      ∃ witness, t.orWitness path = some witness ∧
        1 + t.poly = (1 + p.poly) * witness.poly ∧
        witness.addedGates ≤ 2 * path.length + 1 := by
  induction path with
  | nil =>
      intro t p _ hp
      simp [Tree.subtree] at hp
      subst p
      refine ⟨.one, ?_⟩
      simp [Tree.orWitness, WitnessExpr.poly, WitnessExpr.addedGates]
  | cons b path ih =>
      intro t p ht hp
      cases t with
      | leaf i => simp [Tree.subtree] at hp
      | and l r => simp [Tree.onlyOr] at ht
      | or l r =>
          change l.onlyOr ∧ r.onlyOr at ht
          cases b with
          | false =>
              simp only [Tree.subtree, Bool.false_eq_true, if_false] at hp
              obtain ⟨w, hw, heq, hcost⟩ := ih l p ht.1 hp
              refine ⟨.mul w (.complement (.atom r.poly)), ?_, ?_, ?_⟩
              · simp [Tree.orWitness, hw]
              · simp only [Tree.poly, WitnessExpr.poly]
                calc
                  1 + (l.poly + r.poly + l.poly * r.poly) =
                      (1 + l.poly) * (1 + r.poly) := by ring
                  _ = (1 + p.poly) * (w.poly * (1 + r.poly)) := by rw [heq]; ring
              · simp only [WitnessExpr.addedGates, List.length_cons]
                omega
          | true =>
              simp only [Tree.subtree, if_true] at hp
              obtain ⟨w, hw, heq, hcost⟩ := ih r p ht.2 hp
              refine ⟨.mul w (.complement (.atom l.poly)), ?_, ?_, ?_⟩
              · simp [Tree.orWitness, hw]
              · simp only [Tree.poly, WitnessExpr.poly]
                calc
                  1 + (l.poly + r.poly + l.poly * r.poly) =
                      (1 + r.poly) * (1 + l.poly) := by ring
                  _ = (1 + p.poly) * (w.poly * (1 + l.poly)) := by rw [heq]; ring
              · simp only [WitnessExpr.addedGates, List.length_cons]
                omega


private theorem multilevel_proof : MultilevelClaim := by
  intro n t p path ht hp
  have hdegree := tree_degree_le_n t ht
  refine ⟨hdegree, tree_degree_le_n p (subtree_disjoint path t p ht hp), ?_, ?_⟩
  · intro hand
    obtain ⟨w, hw, heq, hcost⟩ := and_witness path t p hand hp
    refine ⟨w, hw, heq, ?_, hcost⟩
    have hdvd : w.poly ∣ t.poly := by
      refine ⟨p.poly, ?_⟩
      rw [heq, mul_comm]
    exact le_trans (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdvd (tree_poly_ne_zero t))
      hdegree
  · intro hor
    obtain ⟨w, hw, heq, hcost⟩ := or_witness path t p hor hp
    refine ⟨w, hw, heq, ?_, hcost⟩
    have hdvd : w.poly ∣ 1 + t.poly := by
      refine ⟨1 + p.poly, ?_⟩
      rw [heq, mul_comm]
    have hbound : (1 + t.poly).totalDegree ≤ n := by
      apply le_trans (MvPolynomial.totalDegree_add _ _)
      exact max_le (by simp) hdegree
    exact le_trans
      (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdvd (one_add_tree_poly_ne_zero t)) hbound

private theorem zero_defect_certificate {n : ℕ} (q : Poly n) :
    zeroDefectPlaceholder (defectCertificate q) = 0 := by
  simp [zeroDefectPlaceholder, defectCertificate, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]

private theorem substitute_defect_certificate {n : ℕ} (p q : Poly n) :
    substituteDefect p (defectCertificate q) = q * booleanDefect p := by
  simp [substituteDefect, defectCertificate, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_rename, Function.comp_def, MvPolynomial.eval₂_eta]

private theorem degree_one_add_le {n : ℕ} (p : Poly n) (hp : p.totalDegree ≤ n) :
    (1 + p).totalDegree ≤ n := by
  exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) hp)

private theorem and_violation_degree {n : ℕ} (p r : Poly n)
    (hp : p.totalDegree ≤ n) (hr : r.totalDegree ≤ n) :
    ∀ i, (andViolation p r i).totalDegree ≤ 3 * n := by
  have h1p := degree_one_add_le p hp
  have h1r := degree_one_add_le r hr
  have h0 : (p * (1 + p)).totalDegree ≤ 3 * n := by
    apply le_trans (MvPolynomial.totalDegree_mul _ _)
    omega
  have h1 : ((1 + r) * p).totalDegree ≤ 3 * n := by
    apply le_trans (MvPolynomial.totalDegree_mul _ _)
    omega
  have h2 : (p * r * (1 + p)).totalDegree ≤ 3 * n := by
    apply le_trans (MvPolynomial.totalDegree_mul _ _)
    have hh := MvPolynomial.totalDegree_mul p r
    omega
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private theorem or_violation_degree {n : ℕ} (p r : Poly n)
    (hp : p.totalDegree ≤ n) (hr : r.totalDegree ≤ n) :
    ∀ i, (orViolation p r i).totalDegree ≤ 3 * n := by
  have h1p := degree_one_add_le p hp
  have h1r := degree_one_add_le r hr
  have h0 : (p * (1 + p)).totalDegree ≤ 3 * n := by
    apply le_trans (MvPolynomial.totalDegree_mul _ _)
    omega
  have h1 : (r * (1 + p)).totalDegree ≤ 3 * n := by
    apply le_trans (MvPolynomial.totalDegree_mul _ _)
    omega
  have h2 : ((1 + p) * (1 + r) * p).totalDegree ≤ 3 * n := by
    apply le_trans (MvPolynomial.totalDegree_mul _ _)
    have hh := MvPolynomial.totalDegree_mul (1 + p) (1 + r)
    omega
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private theorem local_proof : LocalClaim := by
  intro n p r h hp hr _hh
  constructor
  · intro hf
    change 1 + r = (1 + p) * h at hf
    let q : Fin 3 → Poly n := fun i => if i = 0 then 1 else if i = 1 then h else r
    refine ⟨q, ?_⟩
    intro i
    have hid : q i * booleanDefect p = andViolation p r i := by
      fin_cases i
      · simp [q, booleanDefect, andViolation]
      · simp [q, booleanDefect, andViolation]
        rw [hf]
        ring
      · simp [q, booleanDefect, andViolation]
        ring
    refine ⟨zero_defect_certificate (q i), ?_, and_violation_degree p r hp hr i⟩
    rw [substitute_defect_certificate]
    exact hid
  · intro hf
    change r = p * h at hf
    let q : Fin 3 → Poly n := fun i => if i = 0 then 1 else if i = 1 then h else 1 + r
    refine ⟨q, ?_⟩
    intro i
    have hid : q i * booleanDefect p = orViolation p r i := by
      fin_cases i
      · simp [q, booleanDefect, orViolation]
      · simp [q, booleanDefect, orViolation]
        rw [hf]
        ring
      · simp [q, booleanDefect, orViolation]
        ring
    refine ⟨zero_defect_certificate (q i), ?_, or_violation_degree p r hp hr i⟩
    rw [substitute_defect_certificate]
    exact hid

end AbsorptionCertifiedFactorFull

theorem solution : AbsorptionCertifiedFactorFull.FullStatement :=
  ⟨AbsorptionCertifiedFactorFull.local_proof, AbsorptionCertifiedFactorFull.multilevel_proof⟩

#print axioms solution
