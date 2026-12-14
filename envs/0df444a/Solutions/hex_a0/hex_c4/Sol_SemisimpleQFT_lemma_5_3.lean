-- Prove2me | solution 1 for SemisimpleQFT.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T08:59:18.682609+00:00
-- url     : https://prove2.me/submissions/76d8c561-67e7-4675-9188-a3f47e81f0c6

import Definitions.hex_f3.hex_f6.Def_SemisimpleQFT_Fourier

open scoped BigOperators ComplexConjugate

open SemisimpleQFT

namespace P2M_a0c4fd3e

open Classical in
theorem rep_entry {R : Type*} [Ring R] [Algebra ℂ R] {A B : Subalgebra ℂ R} (hBA : B ≤ A)
    {ΛA ΛB : Type*} {JA JB : Type*} [Fintype JA] [DecidableEq JA] [Fintype JB] [DecidableEq JB]
    (FA : FourierData A ΛA JA) (FB : FourierData B ΛB JB) (tr : JA → JB)
    (h : IsAdapted hBA FA FB tr) (k l : JB) (hkl : FB.lab k = FB.lab l) (P Q : JA) :
    FA.rep (⟨((FB.E k l : B) : R), hBA (FB.E k l).2⟩ : A) P Q =
      if FA.lab P = FA.lab Q ∧ tr P = k ∧ tr Q = l then 1 else 0 := by
  by_cases hPQ : FA.lab P = FA.lab Q
  · by_cases hB : FB.lab (tr P) = FB.lab (tr Q)
    · rw [h.rep_eq _ (FB.E k l).2 P Q hPQ hB]
      have : (⟨((FB.E k l : B) : R), (FB.E k l).2⟩ : B) = FB.E k l := rfl
      rw [this, FB.rep_E hkl, Matrix.single_apply]
      by_cases h1 : tr P = k ∧ tr Q = l
      · simp [hPQ, h1]
      · have h2 : ¬ (k = tr P ∧ l = tr Q) := by
          rintro ⟨rfl, rfl⟩; exact h1 ⟨rfl, rfl⟩
        simp only [h2, if_false]
        rw [if_neg]
        rintro ⟨_, h3⟩; exact h1 h3
    · rw [h.rep_zero _ (FB.E k l).2 P Q hPQ hB]
      rw [if_neg]
      rintro ⟨_, rfl, rfl⟩
      exact hB hkl
  · rw [FA.rep_block _ P Q hPQ, if_neg]
    rintro ⟨h1, _⟩; exact hPQ h1

end P2M_a0c4fd3e

open Classical in
theorem solution {R : Type*} [Ring R] [Algebra ℂ R] {A B : Subalgebra ℂ R} (hBA : B ≤ A)
    {ΛA ΛB : Type*} {JA JB : Type*} [Fintype JA] [DecidableEq JA] [Fintype JB] [DecidableEq JB]
    (FA : FourierData A ΛA JA) (FB : FourierData B ΛB JB) (tr : JA → JB)
    (h : IsAdapted hBA FA FB tr) (k l : JB) (hkl : FB.lab k = FB.lab l) :
    ((FB.E k l : B) : R) =
      ∑ P : JA, ∑ Q : JA,
        if FA.lab P = FA.lab Q ∧ tr P = k ∧ tr Q = l then ((FA.E P Q : A) : R) else 0 := by
  have key : (⟨((FB.E k l : B) : R), hBA (FB.E k l).2⟩ : A) =
      ∑ P : JA, ∑ Q : JA,
        if FA.lab P = FA.lab Q ∧ tr P = k ∧ tr Q = l then FA.E P Q else 0 := by
    apply FA.rep_injective
    ext P' Q'
    rw [P2M_a0c4fd3e.rep_entry hBA FA FB tr h k l hkl P' Q']
    rw [map_sum, Matrix.sum_apply]
    simp_rw [map_sum, Matrix.sum_apply]
    have hterm : ∀ P Q : JA,
        FA.rep (if FA.lab P = FA.lab Q ∧ tr P = k ∧ tr Q = l then FA.E P Q else 0) P' Q' =
          if (FA.lab P = FA.lab Q ∧ tr P = k ∧ tr Q = l) ∧ P = P' ∧ Q = Q' then 1 else 0 := by
      intro P Q
      split_ifs with h1 h2 h2
      · rw [FA.rep_E h1.1, Matrix.single_apply, if_pos h2.2]
      · rw [FA.rep_E h1.1, Matrix.single_apply, if_neg (fun h3 => h2 ⟨h1, h3⟩)]
      · exact absurd h2.1 h1
      · simp
    simp_rw [hterm]
    rw [Finset.sum_eq_single P']
    · rw [Finset.sum_eq_single Q']
      · simp
      · intro b _ hb; simp [hb]
      · intro hb; exact absurd (Finset.mem_univ _) hb
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro c _
      simp [hb]
    · intro hb; exact absurd (Finset.mem_univ _) hb
  have := congrArg (fun a : A => (a : R)) key
  simp only at this
  rw [this]
  push_cast
  apply Finset.sum_congr rfl
  intro P _
  apply Finset.sum_congr rfl
  intro Q _
  split_ifs <;> simp
