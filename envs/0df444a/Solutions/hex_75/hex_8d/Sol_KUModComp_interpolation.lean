-- Prove2me | solution 1 for KUModComp.interpolation
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:14:19.959994+00:00
-- url     : https://prove2.me/submissions/dec9eacf-31e6-4f54-a8d2-2c9e92b01213

import Definitions.hex_8c.hex_4f.Def_KUModComp_lagrangeBasis
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Nontriviality

set_option autoImplicit false
set_option maxHeartbeats 800000
open Polynomial KUModComp
open scoped BigOperators

theorem solution {R : Type*} [CommRing R] {K : ℕ} (β : Fin K → R)
    (hβ : ∀ i j, i ≠ j → IsUnit (β i - β j)) :
    (∀ p : R[X], p.degree < K → (∀ k, p.eval (β k) = 0) → p = 0) ∧
    (∀ p : R[X], p.degree < K → p = ∑ k, C (p.eval (β k)) * lagrangeBasis β k) ∧
    (∀ y : Fin K → R, (∑ k, C (y k) * lagrangeBasis β k).degree < K ∧
      ∀ k, (∑ k', C (y k') * lagrangeBasis β k').eval (β k) = y k) := by
  classical
  have huniq : ∀ p : R[X], p.degree < K → (∀ k, p.eval (β k) = 0) → p = 0 := by
    intro p hp hz
    nontriviality R
    by_cases hp0 : p = 0
    · exact hp0
    have hdiv : (∏ i : Fin K, (X - C (β i))) ∣ p := by
      apply Fintype.prod_dvd_of_coprime
      · intro i j hij
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (hβ i j hij)
      · intro i
        exact Polynomial.dvd_iff_isRoot.mpr (hz i)
    have hmon : (∏ i : Fin K, (X - C (β i))).Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (β i))
    have hd : (∏ i : Fin K, (X - C (β i))).degree = (K : WithBot ℕ) := by
      rw [Polynomial.degree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (β i))]
      simp
    exact False.elim (hmon.not_dvd_of_degree_lt hp0 (by simpa only [hd] using hp) hdiv)
  have hdeg : ∀ k : Fin K, (lagrangeBasis β k).natDegree ≤ K - 1 := by
    intro k
    unfold lagrangeBasis
    calc
      (∏ j ∈ Finset.univ.erase k,
          C (Ring.inverse (β k - β j)) * (X - C (β j))).natDegree ≤
          ∑ j ∈ Finset.univ.erase k,
            (C (Ring.inverse (β k - β j)) * (X - C (β j))).natDegree :=
        Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ j ∈ Finset.univ.erase k, 1 := by
        apply Finset.sum_le_sum
        intro j hj
        exact Polynomial.natDegree_mul_le.trans (by
          simpa only [Polynomial.natDegree_C, zero_add] using Polynomial.natDegree_X_sub_C_le (β j))
      _ = K - 1 := by simp
  have hsumdeg : ∀ y : Fin K → R,
      (∑ k, C (y k) * lagrangeBasis β k).degree < K := by
    intro y
    rcases Nat.eq_zero_or_pos K with hK | hK
    · subst K
      simp
    have hnat : (∑ k, C (y k) * lagrangeBasis β k).natDegree ≤ K - 1 := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro k hk
      exact Polynomial.natDegree_mul_le.trans (by
        simpa only [Polynomial.natDegree_C, zero_add] using hdeg k)
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (WithBot.coe_lt_coe.mpr (lt_of_le_of_lt hnat (Nat.sub_lt hK (by decide))))
  have heval : ∀ i j : Fin K,
      (lagrangeBasis β i).eval (β j) = if i = j then 1 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst j
      simp only [lagrangeBasis, Polynomial.eval_prod, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, if_pos rfl]
      apply Finset.prod_eq_one
      intro j hj
      exact Ring.inverse_mul_cancel _ (hβ i j (Finset.mem_erase.mp hj).1.symm)
    · simp only [lagrangeBasis, Polynomial.eval_prod, if_neg hij]
      apply Finset.prod_eq_zero
        (Finset.mem_erase.mpr ⟨fun hji => hij (Eq.symm hji), Finset.mem_univ j⟩)
      simp
  have hsumval : ∀ (y : Fin K → R) (k : Fin K),
      (∑ i, C (y i) * lagrangeBasis β i).eval (β k) = y k := by
    intro y k
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, heval]
    simp [mul_ite]
  refine ⟨huniq, ?_, ?_⟩
  · intro p hp
    apply sub_eq_zero.mp
    apply huniq
    · exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hp (hsumdeg _))
    · intro k
      simp only [Polynomial.eval_sub, hsumval, sub_self]
  · intro y
    exact ⟨hsumdeg y, hsumval y⟩
