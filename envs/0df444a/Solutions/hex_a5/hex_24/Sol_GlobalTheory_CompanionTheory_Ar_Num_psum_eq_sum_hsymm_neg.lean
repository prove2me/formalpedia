-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.psum_eq_sum_hsymm_neg
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:22:34.091425+00:00
-- url     : https://prove2.me/submissions/e0457bbf-8978-43f6-95d0-295067ebf861

import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Tactic.Ring

open MvPolynomial

set_option autoImplicit false

theorem solution : ∀ (N k : ℕ), 1 ≤ k → ∃ R : ℕ → MvPolynomial (Fin N) ℝ, (∀ a, (R a).IsHomogeneous (k - a)) ∧ (∑ i, X i ^ k : MvPolynomial (Fin N) ℝ) = ∑ a ∈ Finset.Icc 1 k, aeval (fun i => (-X i : MvPolynomial (Fin N) ℝ)) (hsymm (Fin N) ℝ a) * R a := by
  intro N k hk
  classical
  have hp : psum (Fin N) ℝ k = (k : MvPolynomial (Fin N) ℝ) * hsymm (Fin N) ℝ k - ∑ a ∈ Finset.Ico 1 k, hsymm (Fin N) ℝ a * psum (Fin N) ℝ (k-a) := by
    classical
    have hnewton : (k : MvPolynomial (Fin N) ℝ) * hsymm (Fin N) ℝ k =
        ∑ r ∈ Finset.Icc 1 k, hsymm (Fin N) ℝ (k-r) * psum (Fin N) ℝ r := by
      classical
      have hc (k : ℕ) (d : Fin N →₀ ℕ) :
          coeff d (hsymm (Fin N) ℝ k) = if d.degree = k then 1 else 0 := by
        change coeff d (hsymm (Fin N) ℝ k) = if d.sum (fun _ => id) = k then 1 else 0
        classical
        have hm : ∀ s : Multiset (Fin N),
            (s.map (fun i => (X i : MvPolynomial (Fin N) ℝ))).prod =
              monomial s.toFinsupp 1 := by
          intro s
          induction s using Multiset.induction_on with
          | empty => simp
          | @cons a s ih =>
            have h : (a ::ₘ s).toFinsupp = Finsupp.single a 1 + s.toFinsupp := by
              ext j
              simp [Multiset.count_cons, Finsupp.single_apply, add_comm, eq_comm]
            rw [Multiset.map_cons, Multiset.prod_cons, ih, h]
            change monomial (Finsupp.single a 1) 1 * monomial s.toFinsupp 1 = _
            simp only [monomial_mul, one_mul]
        rw [hsymm, coeff_sum]
        simp_rw [hm, coeff_monomial]
        by_cases hd : d.sum (fun _ => id) = k
        · let sd : Sym (Fin N) k := (Sym.equivNatSum (Fin N) k).symm ⟨d, hd⟩
          have hsd : sd.val.toFinsupp = d := by
            change ((Sym.equivNatSum (Fin N) k) sd).val = d
            simp [sd]
          rw [if_pos hd, Finset.sum_eq_single sd]
          · exact if_pos hsd
          · intro b hb hne
            rw [if_neg]
            intro he
            apply hne
            apply Subtype.ext
            exact Multiset.toFinsupp.injective (he.trans hsd.symm)
          · simp
        · rw [if_neg hd]
          apply Finset.sum_eq_zero
          intro b hb
          rw [if_neg]
          intro he
          apply hd
          rw [← he, Multiset.toFinsupp_sum_eq]
          exact b.property
      ext d
      have ht (r : ℕ) (hr : r ∈ Finset.Icc 1 k) (i : Fin N) :
          coeff d (hsymm (Fin N) ℝ (k-r) * X i ^ r) =
            if d.degree = k ∧ r ≤ d i then 1 else 0 := by
        rw [X_pow_eq_monomial, coeff_mul_monomial', hc]
        simp only [Finsupp.single_le_iff, mul_one]
        by_cases hri : r ≤ d i
        · rw [if_pos hri]
          have hdeg := congrArg Finsupp.degree
            (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hri))
          simp only [map_add, Finsupp.degree_single] at hdeg
          have hkr : r ≤ k := (Finset.mem_Icc.mp hr).2
          have heq : (d - Finsupp.single i r).degree = k-r ↔ d.degree = k := by omega
          simp only [heq, hri, and_true]
        · simp [hri]
      rw [show (k : MvPolynomial (Fin N) ℝ) = C (k : ℝ) by simp, coeff_C_mul, hc]
      simp only [psum, Finset.mul_sum, coeff_sum]
      have hsum : (∑ r ∈ Finset.Icc 1 k, ∑ i : Fin N,
          coeff d (hsymm (Fin N) ℝ (k-r) * X i ^ r)) =
          ∑ r ∈ Finset.Icc 1 k, ∑ i : Fin N, if d.degree = k ∧ r ≤ d i then (1:ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro r hr
        apply Finset.sum_congr rfl
        intro i hi
        exact ht r hr i
      rw [hsum]
      by_cases hd : d.degree = k
      · rw [if_pos hd, mul_one]
        simp only [hd, true_and]
        rw [Finset.sum_comm]
        have hcount (i : Fin N) :
            (∑ r ∈ Finset.Icc 1 k, if r ≤ d i then (1:ℝ) else 0) = d i := by
          have hdi : d i ≤ k := (Finsupp.le_degree i d).trans_eq hd
          rw [← Finset.sum_filter]
          have hf : (Finset.Icc 1 k).filter (fun r => r ≤ d i) = Finset.Icc 1 (d i) := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_Icc]
            omega
          rw [hf]
          simp
        simp_rw [hcount]
        rw [← Nat.cast_sum, ← Finsupp.degree_eq_sum, hd]
      · simp [hd]
    have hr : (∑ r ∈ Finset.Icc 1 k, hsymm (Fin N) ℝ (k-r) * psum (Fin N) ℝ r) =
        ∑ a ∈ Finset.Ico 0 k, hsymm (Fin N) ℝ a * psum (Fin N) ℝ (k-a) := by
      apply Finset.sum_bij (fun r _ => k-r)
      · intro r hr
        simp only [Finset.mem_Icc] at hr
        simp only [Finset.mem_Ico]
        omega
      · intro a ha b hb hab
        simp only [Finset.mem_Icc] at ha hb
        omega
      · intro a ha
        refine ⟨k-a, ?_, ?_⟩
        · simp only [Finset.mem_Ico] at ha
          simp only [Finset.mem_Icc]
          omega
        · simp only [Finset.mem_Ico] at ha
          omega
      · intro r hr
        have hrk : r ≤ k := (Finset.mem_Icc.mp hr).2
        rw [Nat.sub_sub_self hrk]
    rw [hr, Finset.sum_eq_sum_Ico_succ_bot hk] at hnewton
    simp only [hsymm_zero, Nat.sub_zero, one_mul, zero_add] at hnewton
    exact eq_sub_iff_add_eq.mpr hnewton.symm
  have hneg (a : ℕ) : aeval (fun i => (-X i : MvPolynomial (Fin N) ℝ)) (hsymm (Fin N) ℝ a) = (-1 : MvPolynomial (Fin N) ℝ)^a * hsymm (Fin N) ℝ a := by
    classical
    simp only [hsymm, map_sum, ← Multiset.prod_hom', aeval_X, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    have hs : s.val.card = a := s.2
    simpa only [Multiset.map_map, Function.comp_def, Multiset.card_map, hs] using
      (Multiset.prod_map_neg (s.val.map (X : Fin N → MvPolynomial (Fin N) ℝ)))
  let R : ℕ → MvPolynomial (Fin N) ℝ := fun a =>
    C ((-1 : ℝ) ^ a) * (if a = k then C (k : ℝ) else -psum (Fin N) ℝ (k-a))
  refine ⟨R, ?_, ?_⟩
  · intro a
    apply IsHomogeneous.C_mul
    split_ifs with ha
    · subst a
      simpa using (isHomogeneous_C (σ := Fin N) (k : ℝ))
    · apply IsHomogeneous.neg
      unfold psum
      apply IsHomogeneous.sum
      intro i hi
      exact isHomogeneous_X_pow i (k-a)
  · change psum (Fin N) ℝ k = _
    have hs (a : ℕ) :
        aeval (fun i => (-X i : MvPolynomial (Fin N) ℝ)) (hsymm (Fin N) ℝ a) * R a =
          if a = k then (k : MvPolynomial (Fin N) ℝ) * hsymm (Fin N) ℝ k
          else -(hsymm (Fin N) ℝ a * psum (Fin N) ℝ (k-a)) := by
      rw [hneg a]
      dsimp only [R]
      simp only [map_pow, map_neg, map_one, map_natCast]
      have hsign : (-1 : MvPolynomial (Fin N) ℝ)^a * (-1)^a = 1 := by
        rw [← mul_pow]
        simp
      split_ifs with ha
      · subst a
        calc
          ((-1 : MvPolynomial (Fin N) ℝ)^k * hsymm (Fin N) ℝ k) *
              ((-1)^k * (k : MvPolynomial (Fin N) ℝ)) =
              ((-1 : MvPolynomial (Fin N) ℝ)^k * (-1)^k) *
                ((k : MvPolynomial (Fin N) ℝ) * hsymm (Fin N) ℝ k) := by ring
          _ = _ := by rw [hsign, one_mul]
      · calc
          ((-1 : MvPolynomial (Fin N) ℝ)^a * hsymm (Fin N) ℝ a) *
              ((-1)^a * -psum (Fin N) ℝ (k-a)) =
              -(((-1 : MvPolynomial (Fin N) ℝ)^a * (-1)^a) *
                (hsymm (Fin N) ℝ a * psum (Fin N) ℝ (k-a))) := by ring
          _ = _ := by rw [hsign, one_mul]
    simp_rw [hs]
    rw [← Finset.add_sum_Ico_eq_sum_Icc hk]
    have hlow : (∑ a ∈ Finset.Ico 1 k,
        if a = k then (k : MvPolynomial (Fin N) ℝ) * hsymm (Fin N) ℝ k
        else -(hsymm (Fin N) ℝ a * psum (Fin N) ℝ (k-a))) =
        -(∑ a ∈ Finset.Ico 1 k, hsymm (Fin N) ℝ a * psum (Fin N) ℝ (k-a)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      rw [if_neg (Nat.ne_of_lt (Finset.mem_Ico.mp ha).2)]
    rw [hlow]
    simpa [sub_eq_add_neg] using hp
