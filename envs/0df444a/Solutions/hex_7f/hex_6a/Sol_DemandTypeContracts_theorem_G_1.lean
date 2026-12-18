-- Prove2me | solution 1 for DemandTypeContracts.theorem_G_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:07:47.095985+00:00
-- url     : https://prove2.me/submissions/3de7171a-777e-4676-9839-c4421b0904f8

import Theorems.hex_d0.hex_88.Thm_DemandTypeContracts_facetNormal_of_demandSet_pair

open scoped BigOperators

namespace DemandTypeContracts

namespace G1

variable {n : ℕ} (v : SignedVector n)

/-- the positive and negative supports -/
def Pp : Finset (Fin n) := Finset.univ.filter fun i => v i = 1
def Nn : Finset (Fin n) := Finset.univ.filter fun i => v i = -1

/-- covering sets: row `i` for positive `i`, column `i` for negative `i`. -/
def hcov (i : Fin n) : Finset (Fin n × Fin n) :=
  if v i = 1 then Finset.univ.filter (fun u => u.1 = i ∧ v u.2 = -1)
  else if v i = -1 then Finset.univ.filter (fun u => u.2 = i ∧ v u.1 = 1)
  else ∅

/-- The coverage function (all weights `1`). -/
def cov (S : Bundle n) : ℝ :=
  ∑ u : Fin n × Fin n, if ∃ i ∈ S, u ∈ hcov v i then (1 : ℝ) else 0

theorem mem_cover_iff (S : Bundle n) (u : Fin n × Fin n) :
    (∃ i ∈ S, u ∈ hcov v i) ↔ (v u.1 = 1 ∧ v u.2 = -1 ∧ (u.1 ∈ S ∨ u.2 ∈ S)) := by
  constructor
  · rintro ⟨i, hi, hu⟩
    unfold hcov at hu
    split_ifs at hu with h1 h2
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨rfl, h⟩ := hu
      exact ⟨h1, h, Or.inl hi⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨rfl, h⟩ := hu
      exact ⟨h, h2, Or.inr hi⟩
    · simp at hu
  · rintro ⟨h1, h2, h3 | h3⟩
    · refine ⟨u.1, h3, ?_⟩
      unfold hcov
      rw [if_pos h1]
      simp [h2]
    · refine ⟨u.2, h3, ?_⟩
      unfold hcov
      rw [if_neg (by rw [h2]; norm_num), if_pos h2]
      simp [h1]

theorem cov_eq (S : Bundle n) :
    cov v S = ((Pp v).card : ℝ) * (Nn v).card -
      ((Pp v \ S).card : ℝ) * (Nn v \ S).card := by
  classical
  unfold cov
  have : ∀ u : Fin n × Fin n, (if ∃ i ∈ S, u ∈ hcov v i then (1 : ℝ) else 0) =
      if (v u.1 = 1 ∧ v u.2 = -1 ∧ (u.1 ∈ S ∨ u.2 ∈ S)) then 1 else 0 := by
    intro u
    by_cases h : ∃ i ∈ S, u ∈ hcov v i
    · rw [if_pos h, if_pos ((mem_cover_iff v S u).mp h)]
    · rw [if_neg h, if_neg (fun h' => h ((mem_cover_iff v S u).mpr h'))]
  rw [Finset.sum_congr rfl (fun u _ => this u), Finset.sum_boole]
  have hset : Finset.univ.filter (fun u : Fin n × Fin n =>
      v u.1 = 1 ∧ v u.2 = -1 ∧ (u.1 ∈ S ∨ u.2 ∈ S)) =
      (Pp v ×ˢ Nn v) \ ((Pp v \ S) ×ˢ (Nn v \ S)) := by
    ext u
    simp only [Pp, Nn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_product]
    tauto
  have hsub : (Pp v \ S) ×ˢ (Nn v \ S) ⊆ Pp v ×ˢ Nn v :=
    Finset.product_subset_product Finset.sdiff_subset Finset.sdiff_subset
  have hle := Finset.card_le_card hsub
  rw [Finset.card_product, Finset.card_product] at hle
  rw [hset, Finset.card_sdiff_of_subset hsub, Finset.card_product, Finset.card_product]
  rw [Nat.cast_sub hle]
  push_cast
  ring

theorem cov_nonneg (S : Bundle n) : 0 ≤ cov v S := by
  unfold cov
  exact Finset.sum_nonneg (fun u _ => by split_ifs <;> norm_num)

theorem cov_isCoverage : IsCoverage (cov v) := by
  classical
  unfold IsCoverage
  refine ⟨Fin n × Fin n, inferInstance, inferInstance, fun _ => 1, hcov v,
    fun _ => one_pos, fun S => ?_⟩
  unfold cov
  refine Finset.sum_congr rfl (fun u _ => ?_)
  congr 1

/-- the prices -/
noncomputable def price (i : Fin n) : ℝ :=
  if v i = 1 then ((Nn v).card : ℝ) - 1 / (2 * (Pp v).card)
  else if v i = -1 then ((Pp v).card : ℝ) - 1 / (2 * (Nn v).card)
  else ((Pp v).card : ℝ) * (Nn v).card + 1

theorem cost_eq (S : Bundle n) :
    bundleCost (price v) S =
      ((S ∩ Pp v).card : ℝ) * (((Nn v).card : ℝ) - 1 / (2 * (Pp v).card)) +
      ((S ∩ Nn v).card : ℝ) * (((Pp v).card : ℝ) - 1 / (2 * (Nn v).card)) +
      ((S \ (Pp v ∪ Nn v)).card : ℝ) * (((Pp v).card : ℝ) * (Nn v).card + 1) := by
  classical
  unfold bundleCost
  rw [← Finset.sum_filter_add_sum_filter_not S (fun i => v i = 1)]
  rw [← Finset.sum_filter_add_sum_filter_not (S.filter fun i => ¬ v i = 1)
    (fun i => v i = -1)]
  have e1 : S.filter (fun i => v i = 1) = S ∩ Pp v := by
    ext i; simp [Pp]
  have e2 : (S.filter fun i => ¬ v i = 1).filter (fun i => v i = -1) = S ∩ Nn v := by
    ext i; simp only [Finset.mem_filter, Finset.mem_inter, Nn, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [h2]; norm_num⟩, h2⟩
  have e3 : (S.filter fun i => ¬ v i = 1).filter (fun i => ¬ v i = -1) =
      S \ (Pp v ∪ Nn v) := by
    ext i; simp [Pp, Nn, and_assoc]
  rw [e1, e2, e3]
  have s1 : ∑ i ∈ S ∩ Pp v, price v i =
      ∑ _i ∈ S ∩ Pp v, (((Nn v).card : ℝ) - 1 / (2 * (Pp v).card)) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have : v i = 1 := by simpa [Pp] using (Finset.mem_inter.mp hi).2
    simp [price, this]
  have s2 : ∑ i ∈ S ∩ Nn v, price v i =
      ∑ _i ∈ S ∩ Nn v, (((Pp v).card : ℝ) - 1 / (2 * (Nn v).card)) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have : v i = -1 := by simpa [Nn] using (Finset.mem_inter.mp hi).2
    simp [price, this]
  have s3 : ∑ i ∈ S \ (Pp v ∪ Nn v), price v i =
      ∑ _i ∈ S \ (Pp v ∪ Nn v), (((Pp v).card : ℝ) * (Nn v).card + 1) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have h := (Finset.mem_sdiff.mp hi).2
    simp only [Pp, Nn, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, not_or] at h
    simp [price, h.1, h.2]
  rw [s1, s2, s3]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

end G1

open G1 in
theorem theorem_G_1_aux :
    ∀ {n : ℕ} (v : SignedVector n), IsTernary v →
      0 < positiveCount v → 0 < negativeCount v →
      ∃ f : Valuation n, NonnegativeValuation f ∧ IsCoverage f ∧ v ∈ facetNormals f := by
  classical
  intro n v hv hpos hneg
  refine ⟨cov v, cov_nonneg v, cov_isCoverage v, ?_⟩
  -- notation
  have hPc : 0 < (Pp v).card := hpos
  have hNc : 0 < (Nn v).card := hneg
  set P := Pp v with hP
  set N := Nn v with hN
  have hPN : Disjoint P N := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [hP, hN, Pp, Nn, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
    rw [hi] at hi'; norm_num at hi'
  set A : ℝ := (P.card : ℝ) with hA
  set B : ℝ := (N.card : ℝ) with hB
  have hA0 : (1 : ℝ) ≤ A := by rw [hA]; exact_mod_cast hPc
  have hB0 : (1 : ℝ) ≤ B := by rw [hB]; exact_mod_cast hNc
  -- utility formula
  have hutil : ∀ S : Bundle n, buyerUtility (cov v) (price v) S =
      ((S ∩ P).card : ℝ) / (2 * A) + ((S ∩ N).card : ℝ) / (2 * B) -
        ((S ∩ P).card : ℝ) * (S ∩ N).card - ((S \ (P ∪ N)).card : ℝ) * (A * B + 1) := by
    intro S
    unfold buyerUtility
    rw [cov_eq, cost_eq]
    have e1 : ((P \ S).card : ℝ) = A - (S ∩ P).card := by
      have := Finset.card_sdiff_add_card_inter P S
      rw [Finset.inter_comm] at this
      rw [hA]; rw [← this]; push_cast; ring
    have e2 : ((N \ S).card : ℝ) = B - (S ∩ N).card := by
      have := Finset.card_sdiff_add_card_inter N S
      rw [Finset.inter_comm] at this
      rw [hB]; rw [← this]; push_cast; ring
    rw [← hP, ← hN, e1, e2]
    field_simp
    ring
  have hbound : ∀ S : Bundle n, buyerUtility (cov v) (price v) S ≤ 1 / 2 := by
    intro S
    rw [hutil]
    have ha : ((S ∩ P).card : ℝ) ≤ A := by
      rw [hA]; exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    have hb : ((S ∩ N).card : ℝ) ≤ B := by
      rw [hB]; exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    have ha' : ((S ∩ P).card : ℝ) / (2 * A) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hb' : ((S ∩ N).card : ℝ) / (2 * B) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hz : (0 : ℝ) ≤ ((S \ (P ∪ N)).card : ℝ) * (A * B + 1) := by positivity
    have hab : (0 : ℝ) ≤ ((S ∩ P).card : ℝ) * (S ∩ N).card := by positivity
    rcases Nat.eq_zero_or_pos (S ∩ P).card with h0 | h0
    · rw [h0]; simp only [Nat.cast_zero, zero_div, zero_mul, zero_add, sub_zero]
      linarith
    rcases Nat.eq_zero_or_pos (S ∩ N).card with h1 | h1
    · rw [h1]; simp only [Nat.cast_zero, zero_div, add_zero, mul_zero, sub_zero]
      linarith
    have : (1 : ℝ) ≤ ((S ∩ P).card : ℝ) * (S ∩ N).card := by
      have h0' : (1 : ℝ) ≤ (S ∩ P).card := by exact_mod_cast h0
      have h1' : (1 : ℝ) ≤ (S ∩ N).card := by exact_mod_cast h1
      nlinarith
    linarith
  have hPu : buyerUtility (cov v) (price v) P = 1 / 2 := by
    rw [hutil]
    have e1 : P ∩ P = P := Finset.inter_self P
    have e2 : P ∩ N = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hPN
    have e3 : P \ (P ∪ N) = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr Finset.subset_union_left
    rw [e1, e2, e3, ← hA]
    simp only [Finset.card_empty, Nat.cast_zero, zero_div, add_zero, mul_zero, sub_zero,
      zero_mul]
    field_simp
  have hNu : buyerUtility (cov v) (price v) N = 1 / 2 := by
    rw [hutil]
    have e1 : N ∩ N = N := Finset.inter_self N
    have e2 : N ∩ P = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hPN.symm
    have e3 : N \ (P ∪ N) = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr Finset.subset_union_right
    rw [e1, e2, e3, ← hB]
    simp only [Finset.card_empty, Nat.cast_zero, zero_div, zero_add, zero_mul, sub_zero]
    field_simp
  -- characterize the maximizers
  have hmax : ∀ S : Bundle n, buyerUtility (cov v) (price v) S = 1 / 2 → S = P ∨ S = N := by
    intro S hS
    rw [hutil] at hS
    have ha : ((S ∩ P).card : ℝ) ≤ A := by
      rw [hA]; exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    have hb : ((S ∩ N).card : ℝ) ≤ B := by
      rw [hB]; exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    have ha' : ((S ∩ P).card : ℝ) / (2 * A) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hb' : ((S ∩ N).card : ℝ) / (2 * B) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hab : (0 : ℝ) ≤ ((S ∩ P).card : ℝ) * (S ∩ N).card := by positivity
    -- no outside items
    have hz : (S \ (P ∪ N)).card = 0 := by
      by_contra hz
      have : (1 : ℝ) ≤ (S \ (P ∪ N)).card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
      have : A * B + 1 ≤ ((S \ (P ∪ N)).card : ℝ) * (A * B + 1) := by
        nlinarith [mul_pos (by linarith : (0:ℝ) < A) (by linarith : (0:ℝ) < B)]
      nlinarith [mul_pos (by linarith : (0:ℝ) < A) (by linarith : (0:ℝ) < B)]
    have hzS : S ⊆ P ∪ N := by
      intro i hi
      by_contra h
      have : i ∈ S \ (P ∪ N) := Finset.mem_sdiff.mpr ⟨hi, h⟩
      rw [Finset.card_eq_zero] at hz
      rw [hz] at this
      simp at this
    rw [hz] at hS
    simp only [Nat.cast_zero, zero_mul, sub_zero] at hS
    rcases Nat.eq_zero_or_pos (S ∩ N).card with h1 | h1
    · -- S ⊆ P and |S ∩ P| = |P|
      rw [h1] at hS
      simp only [Nat.cast_zero, zero_div, add_zero, mul_zero, sub_zero] at hS
      have hcard : (S ∩ P).card = P.card := by
        have : ((S ∩ P).card : ℝ) = A := by
          field_simp at hS; linarith
        rw [hA] at this; exact_mod_cast this
      have hSP : S ∩ P = P := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        (le_of_eq hcard.symm)
      left
      ext i
      constructor
      · intro hi
        rcases Finset.mem_union.mp (hzS hi) with h | h
        · exact h
        · exfalso
          rw [Finset.card_eq_zero] at h1
          have : i ∈ S ∩ N := Finset.mem_inter.mpr ⟨hi, h⟩
          rw [h1] at this; simp at this
      · intro hi
        rw [← hSP] at hi
        exact (Finset.mem_inter.mp hi).1
    rcases Nat.eq_zero_or_pos (S ∩ P).card with h0 | h0
    · rw [h0] at hS
      simp only [Nat.cast_zero, zero_div, zero_add, zero_mul, sub_zero] at hS
      have hcard : (S ∩ N).card = N.card := by
        have : ((S ∩ N).card : ℝ) = B := by
          field_simp at hS; linarith
        rw [hB] at this; exact_mod_cast this
      have hSN : S ∩ N = N := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        (le_of_eq hcard.symm)
      right
      ext i
      constructor
      · intro hi
        rcases Finset.mem_union.mp (hzS hi) with h | h
        · exfalso
          rw [Finset.card_eq_zero] at h0
          have : i ∈ S ∩ P := Finset.mem_inter.mpr ⟨hi, h⟩
          rw [h0] at this; simp at this
        · exact h
      · intro hi
        rw [← hSN] at hi
        exact (Finset.mem_inter.mp hi).1
    · exfalso
      have : (1 : ℝ) ≤ ((S ∩ P).card : ℝ) * (S ∩ N).card := by
        have h0' : (1 : ℝ) ≤ (S ∩ P).card := by exact_mod_cast h0
        have h1' : (1 : ℝ) ≤ (S ∩ N).card := by exact_mod_cast h1
        nlinarith
      linarith
  have hPN' : P ≠ N := by
    intro h
    have : P ∩ N = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hPN
    rw [h, Finset.inter_self] at this
    rw [this] at hNc; simp at hNc
  have hD : demandSet (cov v) (price v) = {P, N} := by
    ext S
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hS
      apply hmax
      apply le_antisymm (hbound S)
      rw [← hPu]; exact hS P
    · rintro (rfl | rfl)
      · intro T; rw [hPu]; exact hbound T
      · intro T; rw [hNu]; exact hbound T
  have key := facetNormal_of_demandSet_pair (cov v) (price v) P N hPN' hD
  have hvfun : (fun i => indicator P i - indicator N i : SignedVector n) = v := by
    funext i
    simp only [indicator, hP, hN, Pp, Nn, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hv i with h | h | h <;> simp [h]
  rw [hvfun] at key
  exact key

end DemandTypeContracts

open DemandTypeContracts in
theorem solution :
    ∀ {n : ℕ} (v : SignedVector n), IsTernary v →
      0 < positiveCount v → 0 < negativeCount v →
      ∃ f : Valuation n, NonnegativeValuation f ∧ IsCoverage f ∧ v ∈ facetNormals f :=
  theorem_G_1_aux
