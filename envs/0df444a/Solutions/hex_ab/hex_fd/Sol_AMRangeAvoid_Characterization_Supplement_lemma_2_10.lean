-- Prove2me | solution 1 for AMRangeAvoid.Characterization.Supplement.lemma_2_10
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:14:55.878046+00:00
-- url     : https://prove2.me/submissions/da3aea85-7f87-4141-a1e2-d472757fd19a

import Mathlib

set_option autoImplicit false

theorem solution (A : Type*) [Group A] [Fintype A] :
    ∃ Γ : Finset A, Subgroup.closure (Γ : Set A) = ⊤ ∧
      Γ.card ≤ Nat.clog 2 (Fintype.card A) := by
  classical
  let C : Finset (Finset A) := Finset.univ.filter fun S =>
    2 ^ S.card ≤ Nat.card (Subgroup.closure (S : Set A))
  have hC : C.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [C]
  obtain ⟨S, hS, hmax⟩ := C.exists_max_image Finset.card hC
  let H : Subgroup A := Subgroup.closure (S : Set A)
  have hgood : 2 ^ S.card ≤ Nat.card H := (Finset.mem_filter.mp hS).2
  have htop : H = ⊤ := by
    by_contra hn
    have hex : ∃ x : A, x ∉ H := by
      by_contra h
      push_neg at h
      exact hn (top_unique (fun x _ => h x))
    obtain ⟨x, hx⟩ := hex
    have hxS : x ∉ S := by
      intro h
      exact hx (Subgroup.subset_closure h)
    let K : Subgroup A := Subgroup.closure ((insert x S : Finset A) : Set A)
    have hle : H ≤ K := by
      apply Subgroup.closure_mono
      intro y hy
      exact Finset.mem_insert_of_mem hy
    have hne : H ≠ K := by
      intro h
      apply hx
      rw [h]
      exact Subgroup.subset_closure (Finset.mem_insert_self x S)
    have hcardlt : Nat.card H < Nat.card K := by
      by_contra h
      exact hne (Subgroup.eq_of_le_of_card_ge hle (Nat.le_of_not_gt h))
    obtain ⟨k, hk⟩ := Subgroup.card_dvd_of_le hle
    have hk2 : 2 ≤ k := by
      by_contra h
      have hk1 : k ≤ 1 := by omega
      have hmul := Nat.mul_le_mul_left (Nat.card H) hk1
      nlinarith
    have hdouble : 2 * Nat.card H ≤ Nat.card K := by
      have hmul := Nat.mul_le_mul_left (Nat.card H) hk2
      nlinarith
    have hinsert : insert x S ∈ C := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change 2 ^ (insert x S).card ≤ Nat.card K
      rw [Finset.card_insert_of_notMem hxS, pow_succ]
      nlinarith
    have hbad := hmax (insert x S) hinsert
    rw [Finset.card_insert_of_notMem hxS] at hbad
    omega
  refine ⟨S, htop, ?_⟩
  have hpower : 2 ^ S.card ≤ Nat.card A := by
    simpa only [htop, Subgroup.card_top] using hgood
  have hbound := (Nat.le_log_of_pow_le (by decide : 1 < 2) hpower).trans
    (Nat.log_le_clog 2 (Nat.card A))
  simpa only [Nat.card_eq_fintype_card] using hbound
