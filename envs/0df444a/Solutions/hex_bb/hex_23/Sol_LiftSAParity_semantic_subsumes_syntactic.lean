-- Prove2me | solution 1 for LiftSAParity.semantic_subsumes_syntactic
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:49:02.453517+00:00
-- url     : https://prove2.me/submissions/6598fec0-03c7-4c53-83ef-abdcb477b4e4

import Mathlib
import Definitions.hex_bd.hex_d4.Def_LiftSAParity_CNF
import Definitions.hex_06.hex_8f.Def_LiftSAParity_SemSAXorRefutation
import Definitions.hex_e9.hex_a2.Def_LiftSAParity_SAXorRefutation

namespace LSS
open LiftSAParity MvPolynomial

theorem norm_nonneg {σ : Type*} (p : MvPolynomial σ ℝ) : 0 ≤ coeffNorm p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem norm_eq_of_subset {σ : Type*} [DecidableEq σ] (p : MvPolynomial σ ℝ)
    (s : Finset (σ →₀ ℕ)) (h : p.support ⊆ s) : coeffNorm p = ∑ m ∈ s, |p.coeff m| := by
  unfold coeffNorm
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff.1 hm, abs_zero]

theorem norm_add {σ : Type*} (p q : MvPolynomial σ ℝ) :
    coeffNorm (p + q) ≤ coeffNorm p + coeffNorm q := by
  classical
  rw [norm_eq_of_subset (p + q) (p.support ∪ q.support) MvPolynomial.support_add,
    norm_eq_of_subset p (p.support ∪ q.support) Finset.subset_union_left,
    norm_eq_of_subset q (p.support ∪ q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [MvPolynomial.coeff_add]
  exact abs_add_le _ _

theorem norm_zero {σ : Type*} : coeffNorm (0 : MvPolynomial σ ℝ) = 0 := by
  simp [coeffNorm]

theorem norm_neg {σ : Type*} (p : MvPolynomial σ ℝ) : coeffNorm (-p) = coeffNorm p := by
  simp [coeffNorm]

theorem norm_sum {σ ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℝ) :
    coeffNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [norm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (norm_add _ _).trans (by linarith)

theorem norm_X_mul {σ : Type*} (v : σ) (q : MvPolynomial σ ℝ) :
    coeffNorm (X v * q) = coeffNorm q := by
  classical
  unfold coeffNorm
  rw [MvPolynomial.support_X_mul, Finset.sum_map]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [addLeftEmbedding_apply]
  rw [MvPolynomial.coeff_X_mul]

theorem parity_symmDiff {V : Type*} [DecidableEq V] (I J : Finset V) (y : V → ZMod 2) :
    parity (symmDiff I J) y = parity I y + parity J y := by
  unfold parity
  have h1 : ∑ v ∈ I, y v = ∑ v ∈ I ∩ J, y v + ∑ v ∈ I \ J, y v := by
    rw [add_comm]
    rw [← Finset.sum_sdiff (Finset.inter_subset_left : I ∩ J ⊆ I), Finset.sdiff_inter_self_left]
  have h2 : ∑ v ∈ J, y v = ∑ v ∈ J ∩ I, y v + ∑ v ∈ J \ I, y v := by
    rw [add_comm]
    rw [← Finset.sum_sdiff (Finset.inter_subset_left : J ∩ I ⊆ J), Finset.sdiff_inter_self_left]
  have h3 : symmDiff I J = (I \ J) ∪ (J \ I) := rfl
  have hd : Disjoint (I \ J) (J \ I) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_sdiff] at ha hb
    exact ha.2 hb.1
  rw [h3, Finset.sum_union hd, h1, h2, Finset.inter_comm J I]
  have h4 : ∑ v ∈ I ∩ J, y v + ∑ v ∈ I ∩ J, y v = 0 := CharTwo.add_self_eq_zero _
  linear_combination -h4

theorem space_two {V : Type*} [DecidableEq V] (a b : Finset V × Bool) :
    monoSpace (Finsupp.single a 1 + Finsupp.single b 1) =
      {y | parity a.1 y = ofBool a.2 ∧ parity b.1 y = ofBool b.2} := by
  ext y
  simp only [monoSpace, Set.mem_setOf_eq, Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply,
    Finsupp.single_apply]
  constructor
  · intro h
    exact ⟨h a (by simp), h b (by simp)⟩
  · rintro ⟨h1, h2⟩ p hp
    by_cases hpa : a = p
    · subst hpa; exact h1
    · by_cases hpb : b = p
      · subst hpb; exact h2
      · simp [hpa, hpb] at hp

theorem XX {σ : Type*} (a b : σ) :
    (X a * X b : MvPolynomial σ ℝ) = monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 := by
  simp [X, monomial_mul]

theorem mem_two {V : Type*} [DecidableEq V] (a b c d : Finset V × Bool)
    (h : monoSpace (Finsupp.single a 1 + Finsupp.single b 1) =
      monoSpace (Finsupp.single c 1 + Finsupp.single d 1)) :
    (X a * X b - X c * X d : MvPolynomial (Finset V × Bool) ℝ) ∈ semIdeal V := by
  rw [XX, XX]
  exact Ideal.subset_span ⟨_, _, h, rfl⟩

theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

theorem parity_mem {V : Type*} [DecidableEq V] (I J : Finset V) :
    (X (I, true) * xorCompAxiom J + X (J, true) * xorCompAxiom I -
        X (symmDiff I J, true) * xorCompAxiom I - xorParityAxiom (I, J) :
      MvPolynomial (Finset V × Bool) ℝ) ∈ semIdeal V := by
  have e : (X (I, true) * xorCompAxiom J + X (J, true) * xorCompAxiom I -
        X (symmDiff I J, true) * xorCompAxiom I - xorParityAxiom (I, J) :
      MvPolynomial (Finset V × Bool) ℝ) =
      (X (symmDiff I J, true) * X (I, true) - X (I, true) * X (J, false)) +
        (X (symmDiff I J, true) * X (I, false) - X (J, true) * X (I, false)) := by
    unfold xorCompAxiom xorParityAxiom
    ring
  rw [e]
  refine Ideal.add_mem _ (mem_two _ _ _ _ ?_) (mem_two _ _ _ _ ?_)
  · rw [space_two, space_two]
    ext y
    simp only [Set.mem_setOf_eq, parity_symmDiff, ofBool]
    rcases zmod2_cases (parity I y) with h1 | h1 <;> rcases zmod2_cases (parity J y) with h2 | h2 <;>
      simp [h1, h2]
  · rw [space_two, space_two]
    ext y
    simp only [Set.mem_setOf_eq, parity_symmDiff, ofBool]
    rcases zmod2_cases (parity I y) with h1 | h1 <;> rcases zmod2_cases (parity J y) with h2 | h2 <;>
      simp [h1, h2]

theorem bool_mem {V : Type*} [DecidableEq V] (Ib : Finset V × Bool) :
    (xorBoolAxiom Ib : MvPolynomial (Finset V × Bool) ℝ) ∈ semIdeal V := by
  have e : (xorBoolAxiom Ib : MvPolynomial (Finset V × Bool) ℝ) =
      monomial (Finsupp.single Ib 1) 1 - monomial (Finsupp.single Ib 1 + Finsupp.single Ib 1) 1 := by
    unfold xorBoolAxiom
    rw [← XX]
    simp only [X]
    ring
  rw [e]
  refine Ideal.subset_span ⟨_, _, ?_, rfl⟩
  ext y
  simp only [monoSpace, Set.mem_setOf_eq, Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply,
    Finsupp.single_apply]
  constructor
  · intro h p hp
    refine h p ?_
    by_cases hh : Ib = p <;> simp [hh] at hp ⊢
  · intro h p hp
    refine h p ?_
    by_cases hh : Ib = p <;> simp [hh] at hp ⊢

/-- the multiplier folded into `c_K` from the parity axiom `(I, J)` -/
noncomputable def fold {V : Type*} [DecidableEq V] (K : Finset V) (IJ : Finset V × Finset V) :
    MvPolynomial (Finset V × Bool) ℝ :=
  (if IJ.2 = K then X (IJ.1, true) else 0) +
    (if IJ.1 = K then X (IJ.2, true) - X (symmDiff IJ.1 IJ.2, true) else 0)

theorem sum_fold {V : Type*} [Fintype V] [DecidableEq V] (IJ : Finset V × Finset V)
    (q : MvPolynomial (Finset V × Bool) ℝ) :
    ∑ K : Finset V, xorCompAxiom K * (fold K IJ * q) =
      (X (IJ.1, true) * xorCompAxiom IJ.2 + X (IJ.2, true) * xorCompAxiom IJ.1 -
        X (symmDiff IJ.1 IJ.2, true) * xorCompAxiom IJ.1) * q := by
  unfold fold
  simp only [mul_add, add_mul, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

theorem norm_fold {V : Type*} [DecidableEq V] (K : Finset V) (IJ : Finset V × Finset V)
    (q : MvPolynomial (Finset V × Bool) ℝ) :
    coeffNorm (fold K IJ * q) ≤
      (if IJ.2 = K then coeffNorm q else 0) + (if IJ.1 = K then 2 * coeffNorm q else 0) := by
  unfold fold
  rw [add_mul]
  refine (norm_add _ _).trans (add_le_add ?_ ?_)
  · split_ifs
    · rw [norm_X_mul]
    · rw [zero_mul, norm_zero]
  · split_ifs
    · rw [sub_mul, sub_eq_add_neg]
      refine (norm_add _ _).trans ?_
      rw [norm_neg, norm_X_mul, norm_X_mul]
      linarith
    · rw [zero_mul, norm_zero]

end LSS

open LiftSAParity MvPolynomial LSS in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (φ : CNF V)
    (π : SAXorRefutation φ) : ∃ π' : SemSAXorRefutation φ, π'.coeffSize ≤ 3 * π.coeffSize := by
  classical
  let qC : Finset V → MvPolynomial (Finset V × Bool) ℝ := fun K =>
    π.qComp K + ∑ IJ : Finset V × Finset V, fold K IJ * π.qParity IJ
  have hsum : ∑ K : Finset V, xorCompAxiom K * qC K =
      ∑ K : Finset V, xorCompAxiom K * π.qComp K +
        ∑ IJ : Finset V × Finset V,
          (X (IJ.1, true) * xorCompAxiom IJ.2 + X (IJ.2, true) * xorCompAxiom IJ.1 -
            X (symmDiff IJ.1 IJ.2, true) * xorCompAxiom IJ.1) * π.qParity IJ := by
    simp only [qC, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun IJ _ => sum_fold IJ (π.qParity IJ)
  refine ⟨⟨π.qClause, qC, π.h, π.h_form, ?_⟩, ?_⟩
  · have hid := π.identity
    have e : (∑ C : φ, xorClauseMono C.1 * π.qClause C) + (∑ I : Finset V, xorCompAxiom I * qC I) +
        π.h + 1 =
        ∑ IJ : Finset V × Finset V,
          (X (IJ.1, true) * xorCompAxiom IJ.2 + X (IJ.2, true) * xorCompAxiom IJ.1 -
            X (symmDiff IJ.1 IJ.2, true) * xorCompAxiom IJ.1 - xorParityAxiom IJ) * π.qParity IJ -
        ∑ Ib : Finset V × Bool, xorBoolAxiom Ib * π.qBool Ib := by
      rw [hsum]
      simp only [sub_mul, Finset.sum_sub_distrib]
      linear_combination hid
    rw [e]
    refine Ideal.sub_mem _ (Ideal.sum_mem _ fun IJ _ => ?_) (Ideal.sum_mem _ fun Ib _ => ?_)
    · exact Ideal.mul_mem_right _ _ (parity_mem IJ.1 IJ.2)
    · exact Ideal.mul_mem_right _ _ (bool_mem Ib)
  · have hK : ∀ K : Finset V, coeffNorm (qC K) ≤ coeffNorm (π.qComp K) +
        ∑ IJ : Finset V × Finset V, ((if IJ.2 = K then coeffNorm (π.qParity IJ) else 0) +
          (if IJ.1 = K then 2 * coeffNorm (π.qParity IJ) else 0)) := by
      intro K
      refine (norm_add _ _).trans (add_le_add le_rfl ?_)
      exact (norm_sum _ _).trans (Finset.sum_le_sum fun IJ _ => norm_fold K IJ _)
    have htot : ∑ K : Finset V, ∑ IJ : Finset V × Finset V,
        ((if IJ.2 = K then coeffNorm (π.qParity IJ) else 0) +
          (if IJ.1 = K then 2 * coeffNorm (π.qParity IJ) else 0)) =
        3 * ∑ IJ : Finset V × Finset V, coeffNorm (π.qParity IJ) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun IJ _ => ?_
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      ring
    have h1 : ∑ K : Finset V, coeffNorm (qC K) ≤ ∑ K : Finset V, coeffNorm (π.qComp K) +
        3 * ∑ IJ : Finset V × Finset V, coeffNorm (π.qParity IJ) := by
      rw [← htot, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun K _ => hK K
    have n1 : 0 ≤ ∑ C : φ, coeffNorm (π.qClause C) := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have n2 : 0 ≤ ∑ I : Finset V, coeffNorm (π.qComp I) := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have n3 : 0 ≤ ∑ Ib : Finset V × Bool, coeffNorm (π.qBool Ib) :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    have n4 : 0 ≤ ∑ IJ : Finset V × Finset V, coeffNorm (π.qParity IJ) :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    have n5 := norm_nonneg π.h
    unfold SemSAXorRefutation.coeffSize SAXorRefutation.coeffSize
    simp only
    linarith
