-- Prove2me | solution 1 for EqualPay.lemma_5_5
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:21:39.401866+00:00
-- url     : https://prove2.me/submissions/0cb43aac-74b5-420f-bd1a-a0be3df31a57

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model
import Definitions.hex_29.hex_43.Def_EqualPay_RewardClasses
import Definitions.hex_e0.hex_be.Def_EqualPay_Alg3

set_option autoImplicit false

open EqualPay Finset

theorem solution {n m : ℕ} (I : Instance n m) (hI : I.IsValid) (hsub : IsSubadditive I.f)
    (αs : Fin n → ℝ) (hαs : IsContract αs) (hsum : ∑ i, αs i < 1) (Ss : Finset (Fin m)) (hSs : I.IsNE αs Ss)
    (tr : Alg3Trace n) (htr : IsAlg3Run I αs Ss tr) (hline : tr.large ≠ none) :
    IsEqualPay tr.out ∧ ∃ S, I.IsNE tr.out S ∧ (2 / 9) * I.principalUtil αs Ss ≤ I.principalUtil tr.out S := by
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp hline
  unfold IsAlg3Run at htr
  rw [hz] at htr
  obtain ⟨_, ha, hlarge, hout⟩ := htr
  rw [hout]
  constructor
  · intro i j hi hj
    by_cases h : i = z <;> by_cases g : j = z <;> simp_all only [if_pos, if_neg, ne_eq, not_true_eq_false, not_false_eq_true]
  let t := (αs z + 1) / 2
  let U := I.part Ss z
  let R := I.rest Ss z
  have hU : U ⊆ I.actions z := by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
  obtain ⟨T, hm, hbest⟩ := exists_max_image (I.actions z).powerset
    (fun T => t * I.f T - I.cost T) ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  have hT := mem_powerset.mp hm
  have owns (j) (hj : j ∈ T) : I.owner j = z := (mem_filter.mp (hT hj)).2
  refine ⟨T, ?_, ?_⟩
  · intro i D hD
    by_cases hi : i = z
    · subst i
      have hr : I.rest T z = ∅ := by
        ext j
        simp only [Instance.rest, mem_filter, notMem_empty, iff_false]
        exact fun h => h.2 (owns j h.1)
      have ht : I.part T z = T := filter_true_of_mem owns
      simp only [if_pos rfl, hr, empty_union, ht]
      exact hbest D (mem_powerset.mpr hD)
    · have hp : I.part T i = ∅ := by
        ext j
        simp only [Instance.part, mem_filter, notMem_empty, iff_false]
        exact fun h => hi (h.2.symm.trans (owns j h.1))
      have hc : 0 ≤ I.cost D := sum_nonneg fun j _ => hI.1.1 j
      simp [hi, hp, Instance.cost] at hc ⊢
      exact hc
  · have hpart : R ∪ U = Ss := by
      ext j
      simp [R, U, Instance.rest, Instance.part]
      tauto
    have hs : I.f Ss ≤ I.f R + I.f U := hpart ▸ hsub R U
    have hnr : 0 ≤ I.f R := by simpa only [hI.1.2.2] using hI.1.2.1 (empty_subset R)
    have hnu : 0 ≤ I.f U := by simpa only [hI.1.2.2] using hI.1.2.1 (empty_subset U)
    have hns : 0 ≤ I.f Ss := by simpa only [hI.1.2.2] using hI.1.2.1 (empty_subset Ss)
    have hmT : I.f T ≤ I.f (R ∪ T) := hI.1.2.1 subset_union_right
    have htot : αs z ≤ ∑ i, αs i := single_le_sum (f := αs) (fun i _ => (hαs i).1) (mem_univ z)
    have haz := (hαs z).2
    have pos : 0 < 1 - αs z := by linarith
    change 4 * I.f R ≤ (1 - αs z) * I.f U at hlarge
    have hraw : t * I.f U - I.cost U ≤ t * I.f T - I.cost T := hbest _ (mem_powerset.mpr hU)
    have hbase : αs z * I.f (R ∪ T) - I.cost T ≤ αs z * I.f Ss - I.cost U := hSs z T hT
    have hhalf : I.f U ≤ 2 * I.f T := by
      apply le_of_mul_le_mul_left _ pos
      dsimp [t] at hraw
      linarith [mul_le_mul_of_nonneg_left hmT (hαs z).1,
        mul_le_mul_of_nonneg_left hs (hαs z).1, mul_le_mul_of_nonneg_right haz hnr]
    have hr : 4 * I.f Ss ≤ 9 * I.f T := by
      linarith [mul_le_mul_of_nonneg_right ha.le hnu]
    unfold Instance.principalUtil
    rw [sum_ite_eq' univ z, if_pos (mem_univ z)]
    linarith [mul_le_mul_of_nonneg_left hr pos.le, mul_le_mul_of_nonneg_right htot hns]
