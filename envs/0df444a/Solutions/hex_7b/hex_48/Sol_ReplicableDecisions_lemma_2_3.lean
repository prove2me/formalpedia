-- Prove2me | solution 1 for ReplicableDecisions.lemma_2_3
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:54:24.102314+00:00
-- url     : https://prove2.me/submissions/8920674d-bd07-49f0-ba0f-52e5a7b3a2af

import Mathlib
import Definitions.hex_c7.hex_a4.Def_ReplicableDecisions_hopSeparation

open scoped BigOperators

namespace HopRefinementProof

open ReplicableDecisions

noncomputable def sqrtVector {Z : Type} [Fintype Z] (P : Z → ℝ) : EuclideanSpace ℝ Z :=
  WithLp.toLp 2 (fun z => Real.sqrt (P z))

lemma sqrtVector_norm_sq {Z : Type} [Fintype Z] (P Q : Z → ℝ)
    (hP : P ∈ stdSimplex ℝ Z) (hQ : Q ∈ stdSimplex ℝ Z) :
    ‖sqrtVector P - sqrtVector Q‖ ^ 2 = 2 * hellingerSq P Q := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hsum : (∑ z, (Real.sqrt (P z) - Real.sqrt (Q z)) ^ 2) =
      ∑ z, (P z + Q z - 2 * Real.sqrt (P z * Q z)) := by
    apply Finset.sum_congr rfl
    intro z hz
    rw [Real.sqrt_mul (hP.1 z)]
    nlinarith [Real.sq_sqrt (hP.1 z), Real.sq_sqrt (hQ.1 z)]
  change (∑ z, (Real.sqrt (P z) - Real.sqrt (Q z)) ^ 2) = _
  rw [hsum]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    hP.2, hQ.2, hellingerSq, FuchsVdGraaf.bhattacharyya]
  ring

lemma sqrtVector_norm {Z : Type} [Fintype Z] (P Q : Z → ℝ)
    (hP : P ∈ stdSimplex ℝ Z) (hQ : Q ∈ stdSimplex ℝ Z) :
    ‖sqrtVector P - sqrtVector Q‖ = Real.sqrt 2 * hellinger P Q := by
  have hsq := sqrtVector_norm_sq P Q hP hQ
  have hnon : 0 ≤ hellingerSq P Q := by nlinarith [sq_nonneg ‖sqrtVector P - sqrtVector Q‖]
  have hsqrt := Real.sq_sqrt hnon
  have htwo : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hn : 0 ≤ Real.sqrt 2 * hellinger P Q := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  apply (sq_eq_sq₀ (norm_nonneg _) hn).mp
  rw [mul_pow]
  change ‖sqrtVector P - sqrtVector Q‖ ^ 2 = Real.sqrt 2 ^ 2 * Real.sqrt (hellingerSq P Q) ^ 2
  rw [htwo, hsqrt, hsq]

lemma hellinger_triangle {Z : Type} [Fintype Z] (P Q R : Z → ℝ)
    (hP : P ∈ stdSimplex ℝ Z) (hQ : Q ∈ stdSimplex ℝ Z) (hR : R ∈ stdSimplex ℝ Z) :
    hellinger P R ≤ hellinger P Q + hellinger Q R := by
  have ht := norm_sub_le_norm_sub_add_norm_sub (sqrtVector P) (sqrtVector Q) (sqrtVector R)
  rw [sqrtVector_norm P R hP hR, sqrtVector_norm P Q hP hQ,
    sqrtVector_norm Q R hQ hR, ← mul_add] at ht
  exact le_of_mul_le_mul_left ht (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))

lemma hellinger_self {Z : Type} [Fintype Z] (P : Z → ℝ)
    (hP : P ∈ stdSimplex ℝ Z) : hellinger P P = 0 := by
  have h := sqrtVector_norm P P hP hP
  simp only [sub_self, norm_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (ne_of_gt (Real.sqrt_pos.2 (by norm_num)))

lemma chainMaxStep_nonneg {ι : Type*} {Z : Type} [Fintype Z]
    (E : Experiment ι Z) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (Q : Fin (ℓ + 1) → ι) :
    0 ≤ chainMaxStep E Q := by
  exact le_ciSup_of_le (Set.finite_range _).bddAbove ⟨0, by omega⟩
    (Real.sqrt_nonneg _)

lemma chainValues_bddBelow {ι : Type*} {Z : Type} [Fintype Z]
    (E : Experiment ι Z) (Γ : ι → Set Bool) (L : ℕ) :
    BddBelow (chainValues E Γ L) := by
  refine ⟨0, ?_⟩
  rintro v ⟨ℓ, hℓ, hℓL, Q, hQ0, hQlast, rfl⟩
  exact chainMaxStep_nonneg E hℓ Q

lemma chainValues_nonempty {ι : Type*} {Z : Type} [Fintype Z]
    (E : Experiment ι Z) (Γ : ι → Set Bool)
    (hA₀ : (forcedClass Γ false).Nonempty)
    (hA₁ : (forcedClass Γ true).Nonempty) {L : ℕ} (hL : 1 ≤ L) :
    (chainValues E Γ L).Nonempty := by
  classical
  obtain ⟨x, hx⟩ := hA₀
  obtain ⟨y, hy⟩ := hA₁
  let Q : Fin 2 → ι := fun j => if j.val = 0 then x else y
  refine ⟨chainMaxStep E Q, 1, by omega, hL, Q, ?_, ?_, rfl⟩
  · simpa [Q] using hx
  · simpa [Q] using hy

lemma compress_chain {ι : Type*} {Z : Type} [Fintype Z]
    (E : Experiment ι Z) {a L ℓ : ℕ} (ha : 1 ≤ a) (hL : 1 ≤ L)
    (hℓ : 1 ≤ ℓ) (hℓL : ℓ ≤ a * L) (Q : Fin (ℓ + 1) → ι) :
    ∃ Q' : Fin (L + 1) → ι,
      Q' 0 = Q 0 ∧ Q' (Fin.last L) = Q (Fin.last ℓ) ∧
      chainMaxStep E Q' ≤ (a : ℝ) * chainMaxStep E Q := by
  classical
  let M := chainMaxStep E Q
  have hM : 0 ≤ M := chainMaxStep_nonneg E hℓ Q
  let Qn : ℕ → ι := fun j => Q ⟨min j ℓ, by omega⟩
  have hstep (j : ℕ) : hellinger (E.P (Qn j)) (E.P (Qn (j + 1))) ≤ M := by
    by_cases hj : j < ℓ
    · have hj' : j + 1 ≤ ℓ := by omega
      have h := le_ciSup (Set.finite_range
        (fun k : Fin ℓ => hellinger (E.P (Q k.castSucc)) (E.P (Q k.succ)))).bddAbove
        (⟨j, hj⟩ : Fin ℓ)
      simpa only [Qn, Nat.min_eq_left (Nat.le_of_lt hj), Nat.min_eq_left hj', M,
        chainMaxStep, Fin.castSucc_mk, Fin.succ_mk] using h
    · have hj' : ℓ ≤ j := by omega
      have hj'' : ℓ ≤ j + 1 := by omega
      simp only [Qn, Nat.min_eq_right hj', Nat.min_eq_right hj'']
      rw [hellinger_self _ (E.mem_simplex _)]
      exact hM
  have hsegment (j t : ℕ) :
      hellinger (E.P (Qn j)) (E.P (Qn (j + t))) ≤ (t : ℝ) * M := by
    induction t with
    | zero => simp [hellinger_self _ (E.mem_simplex _)]
    | succ t ih =>
      have ht := hellinger_triangle (E.P (Qn j)) (E.P (Qn (j + t)))
        (E.P (Qn (j + (t + 1)))) (E.mem_simplex _) (E.mem_simplex _) (E.mem_simplex _)
      have hs := hstep (j + t)
      simp only [Nat.add_assoc] at hs
      push_cast
      linarith
  let Q' : Fin (L + 1) → ι := fun j => Qn (a * j.val)
  refine ⟨Q', ?_, ?_, ?_⟩
  · simp [Q', Qn]
  · simp [Q', Qn, Nat.min_eq_right hℓL, Fin.last]
  · haveI : Nonempty (Fin L) := ⟨⟨0, by omega⟩⟩
    apply ciSup_le
    intro j
    have h := hsegment (a * j.val) a
    simpa only [Q', Fin.val_castSucc, Fin.val_succ, Nat.mul_add, Nat.mul_one] using h

end HopRefinementProof

open ReplicableDecisions HopRefinementProof

theorem solution {ι : Type*} {Z : Type} [Fintype ι] [Fintype Z] (E : Experiment ι Z)
    (Γ : ι → Set Bool) (hΓ : ∀ i, (Γ i).Nonempty)
    (hA₀ : (forcedClass Γ false).Nonempty)
    (hA₁ : (forcedClass Γ true).Nonempty) {a L : ℕ} (ha : 1 ≤ a) (hL : 1 ≤ L) :
    hopSeparation E Γ L / a ≤ hopSeparation E Γ (a * L) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  change hopSeparation E Γ L / a ≤ sInf (chainValues E Γ (a * L))
  apply le_csInf (chainValues_nonempty E Γ hA₀ hA₁ (by nlinarith : 1 ≤ a * L))
  rintro v ⟨ℓ, hℓ, hℓL, Q, hQ0, hQlast, rfl⟩
  obtain ⟨Q', hQ'0, hQ'last, hmax⟩ := compress_chain E ha hL hℓ hℓL Q
  have hlow : hopSeparation E Γ L ≤ chainMaxStep E Q' := by
    apply csInf_le (chainValues_bddBelow E Γ L)
    refine ⟨L, hL, le_rfl, Q', ?_, ?_, rfl⟩
    · simpa only [hQ'0] using hQ0
    · simpa only [hQ'last] using hQlast
  apply (div_le_iff₀ haR).2
  simpa only [mul_comm] using hlow.trans hmax
