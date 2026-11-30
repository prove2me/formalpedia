-- Prove2me | solution 1 for PolyTimeMBLG.Monotone.Alg.count_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:38:32.976089+00:00
-- url     : https://prove2.me/submissions/5f0cf874-7927-469a-8fcc-4273ddd5924b

import Mathlib

namespace PolyTimeMBLG.Monotone.Alg.CBAux

open Finset

variable {n : ℕ}

theorem card_gap (p : ℕ → Prop) [DecidablePred p] {j i : ℕ} (hji : j < i)
    (hgap : ∀ k, j < k → k < i → ¬ p k) :
    ((range i).filter p).card = ((range j).filter p).card + if p j then 1 else 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, i = j + 1 + d := ⟨i - (j + 1), by omega⟩
  induction d with
  | zero =>
    rw [Nat.add_zero, range_add_one, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp)]
    · simp
  | succ d ih =>
    rw [show j + 1 + (d + 1) = (j + 1 + d) + 1 by omega, range_add_one, filter_insert,
      if_neg (hgap _ (by omega) (by omega))]
    exact ih (by omega) (fun k hk1 hk2 => hgap k hk1 (by omega))

def cnt (c : ℕ → Bool) (o : ℕ → Fin n → Bool) (i : ℕ) (y : Fin n → Bool) : ℕ :=
  ((range i).filter (fun j => c j = true ∧ o j = y)).card

def Cr (c : ℕ → Bool) (i : ℕ) : ℕ := ((range i).filter (fun j => c j = true)).card

def Phi (xs : List (Fin n → Bool)) (c : ℕ → Bool) (o : ℕ → Fin n → Bool) (i : ℕ) : ℕ :=
  ∑ y ∈ univ.filter (fun y => y ∉ xs.take i), (2 ^ cnt c o i y - 1)

theorem not_mem_take_self (xs : List (Fin n → Bool)) (hxs : xs.Nodup) (j : ℕ)
    (hj : j < xs.length) : xs[j] ∉ xs.take j := by
  intro h
  obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.1 h
  rw [List.getElem_take] at hke
  have hk' : k < j := by simp at hk; omega
  have := (List.Nodup.getElem_inj_iff hxs).1 hke
  omega

theorem mem_take_of_lt (xs : List (Fin n → Bool)) (j i : ℕ) (hji : j < i)
    (hj : j < xs.length) : xs[j] ∈ xs.take i := by
  have h : j < (xs.take i).length := by simp; omega
  have := List.getElem_mem h
  rwa [List.getElem_take] at this

theorem phi_zero (xs : List (Fin n → Bool)) (c : ℕ → Bool) (o : ℕ → Fin n → Bool) (i : ℕ)
    (h : ∀ k < i, c k = false) : Phi xs c o i = 0 := by
  unfold Phi
  apply Finset.sum_eq_zero
  intro y _
  have : cnt c o i y = 0 := by
    unfold cnt
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k hk ⟨hc, _⟩
    have := h k (Finset.mem_range.1 hk)
    simp_all
  simp [this]

theorem phi_step (xs : List (Fin n → Bool)) (hxs : xs.Nodup) (c : ℕ → Bool)
    (o : ℕ → Fin n → Bool) {j i : ℕ} (hji : j < i) (hiN : i ≤ xs.length)
    (hgap : ∀ k, j < k → k < i → c k = false) (hcj : c j = true)
    (hupi : ∀ x ∈ xs.take i, ∀ y, x ≤ y → y ∈ xs.take i)
    (hoj : o j ∉ xs.take j)
    (hminj : ∀ w, w ∉ xs.take j → (∀ z, w < z → z ∈ xs.take j) →
      cnt c o j (o j) ≤ cnt c o j w) :
    Phi xs c o i ≤ Phi xs c o j + 1 := by
  classical
  have hcnt : ∀ y, cnt c o i y = cnt c o j y + if o j = y then 1 else 0 := by
    intro y
    unfold cnt
    rw [card_gap _ hji (fun k h1 h2 hk => by have := hgap k h1 h2; simp_all)]
    simp [hcj]
  have hj : j < xs.length := by omega
  have hxj := not_mem_take_self xs hxs j hj
  have hxi := mem_take_of_lt xs j i hji hj
  set s := univ.filter (fun m => xs[j] ≤ m ∧ m ∉ xs.take j) with hs
  have hne : s.Nonempty := ⟨xs[j], by simp [s, hxj]⟩
  obtain ⟨m, hm1, hm2⟩ := Finset.exists_maximal hne
  simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hm1 hm2
  have hmi : m ∈ xs.take i := hupi _ hxi m hm1.1
  have hmM : ∀ z, m < z → z ∈ xs.take j := by
    intro z hz
    by_contra hzn
    have := hm2 ⟨le_trans hm1.1 hz.le, hzn⟩ hz.le
    exact absurd hz (not_lt_of_ge this)
  have hmin := hminj m hm1.2 hmM
  have hsub : xs.take j ⊆ xs.take i := List.take_subset_take_left xs hji.le
  set T := univ.filter (fun y => y ∉ xs.take j) with hT
  have hmT : m ∈ T := by simp [T, hm1.2]
  have h1 : Phi xs c o i ≤ ∑ y ∈ T.erase m, (2 ^ cnt c o i y - 1) := by
    unfold Phi
    apply Finset.sum_le_sum_of_subset
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    simp only [T, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => hy (h ▸ hmi), fun h => hy (hsub h)⟩
  have h2 : ∑ y ∈ T.erase m, (2 ^ cnt c o i y - 1) ≤
      ∑ y ∈ T.erase m, ((2 ^ cnt c o j y - 1) +
        if y = o j then 2 ^ cnt c o j (o j) else 0) := by
    apply Finset.sum_le_sum
    intro y _
    rw [hcnt y]
    by_cases h : o j = y
    · subst h
      simp only [if_true, pow_succ]
      have := Nat.one_le_two_pow (n := cnt c o j (o j))
      omega
    · simp [h, Ne.symm h]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at h2
  have h3 : Phi xs c o j = ∑ y ∈ T.erase m, (2 ^ cnt c o j y - 1) + (2 ^ cnt c o j m - 1) := by
    unfold Phi
    rw [Finset.sum_erase_add _ _ hmT]
  by_cases hom : o j = m
  · have : o j ∉ T.erase m := by simp [hom]
    rw [if_neg this] at h2
    omega
  · have hpow : 2 ^ cnt c o j (o j) ≤ 2 ^ cnt c o j m :=
      Nat.pow_le_pow_right (by norm_num) hmin
    have := Nat.one_le_two_pow (n := cnt c o j (o j))
    split_ifs at h2 <;> omega

theorem key (xs : List (Fin n → Bool)) (hxs : xs.Nodup)
    (c : ℕ → Bool) (o : ℕ → Fin n → Bool)
    (hcr : ∀ i < xs.length, c i = true →
      (∀ x ∈ xs.take i, ∀ y, x ≤ y → y ∈ xs.take i) ∧ o i ∉ xs.take i ∧
      ∀ w, w ∉ xs.take i → (∀ z, w < z → z ∈ xs.take i) →
        cnt c o i (o i) ≤ cnt c o i w) :
    ∀ i, i < xs.length → c i = true → Phi xs c o i ≤ Cr c i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hiN hci
    by_cases hF : ((range i).filter (fun k => c k = true)).Nonempty
    · set j := ((range i).filter (fun k => c k = true)).max' hF with hjdef
      have hjmem := Finset.max'_mem _ hF
      rw [← hjdef] at hjmem
      simp only [Finset.mem_filter, Finset.mem_range] at hjmem
      have hgap : ∀ k, j < k → k < i → c k = false := by
        intro k h1 h2
        by_contra hk
        have : k ≤ j := Finset.le_max' _ k (by simp [h2]; simpa using hk)
        omega
      have hih := ih j hjmem.1 (by omega) hjmem.2
      have hCr : Cr c i = Cr c j + 1 := by
        unfold Cr
        rw [card_gap _ hjmem.1 (fun k h1 h2 hk => by have := hgap k h1 h2; simp_all)]
        simp [hjmem.2]
      have := phi_step xs hxs c o hjmem.1 hiN.le hgap hjmem.2 (hcr i hiN hci).1
        (hcr j (by omega) hjmem.2).2.1 (hcr j (by omega) hjmem.2).2.2
      omega
    · rw [phi_zero xs c o i]
      · exact Nat.zero_le _
      · intro k hk
        by_contra h
        exact hF ⟨k, by simp [hk]; simpa using h⟩

theorem main {n : ℕ} (xs : List (Fin n → Bool)) (hxs : xs.Nodup)
    (c : ℕ → Bool) (o : ℕ → Fin n → Bool)
    (hcr : ∀ i < xs.length, c i = true →
      (∀ x ∈ xs.take i, ∀ y, x ≤ y → y ∈ xs.take i) ∧ o i ∉ xs.take i ∧
      ∀ w, w ∉ xs.take i → (∀ z, w < z → z ∈ xs.take i) →
        cnt c o i (o i) ≤ cnt c o i w)
    (y : Fin n → Bool) : cnt c o xs.length y ≤ n + 1 := by
  have hN : xs.length ≤ 2 ^ n := by
    rw [← List.toFinset_card_of_nodup hxs]
    have := Finset.card_le_univ xs.toFinset
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using this
  have hbound : ∀ i < xs.length, c i = true → cnt c o i (o i) ≤ n := by
    intro i hi hci
    have hP := key xs hxs c o hcr i hi hci
    have hsingle : 2 ^ cnt c o i (o i) - 1 ≤ Phi xs c o i := by
      unfold Phi
      exact Finset.single_le_sum (f := fun y => 2 ^ cnt c o i y - 1) (fun _ _ => Nat.zero_le _)
        (by simpa using (hcr i hi hci).2.1)
    have hC : Cr c i ≤ i := by
      unfold Cr
      exact (Finset.card_filter_le _ _).trans (by simp)
    have h1 := Nat.one_le_two_pow (n := cnt c o i (o i))
    have : 2 ^ cnt c o i (o i) ≤ 2 ^ n := by omega
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this
  by_cases hG : ((range xs.length).filter (fun j => c j = true ∧ o j = y)).Nonempty
  · set i := ((range xs.length).filter (fun j => c j = true ∧ o j = y)).max' hG with hidef
    have himem := Finset.max'_mem _ hG
    rw [← hidef] at himem
    simp only [Finset.mem_filter, Finset.mem_range] at himem
    have hgap : ∀ k, i < k → k < xs.length → ¬ (c k = true ∧ o k = y) := by
      intro k h1 h2 hk
      have : k ≤ i := Finset.le_max' _ k (by simp [h2, hk])
      omega
    have hc : cnt c o xs.length y = cnt c o i y + 1 := by
      unfold cnt
      rw [card_gap _ himem.1 hgap, if_pos himem.2]
    have := hbound i himem.1 himem.2.1
    rw [himem.2.2] at this
    omega
  · have : cnt c o xs.length y = 0 := by
      unfold cnt
      rw [Finset.card_eq_zero]
      exact Finset.not_nonempty_iff_eq_empty.1 hG
    omega

end PolyTimeMBLG.Monotone.Alg.CBAux

open PolyTimeMBLG.Monotone.Alg.CBAux in
theorem solution {n : ℕ} (xs : List (Fin n → Bool)) (hxs : xs.Nodup)
    (c : ℕ → Bool) (o : ℕ → Fin n → Bool)
    (hcr : ∀ i < xs.length, c i = true →
      (∀ x ∈ xs.take i, ∀ y, x ≤ y → y ∈ xs.take i) ∧ o i ∉ xs.take i ∧
      ∀ w, w ∉ xs.take i → (∀ z, w < z → z ∈ xs.take i) →
        ((Finset.range i).filter (fun j => c j = true ∧ o j = o i)).card ≤
          ((Finset.range i).filter (fun j => c j = true ∧ o j = w)).card)
    (y : Fin n → Bool) :
    ((Finset.range xs.length).filter (fun j => c j = true ∧ o j = y)).card ≤ n + 1 :=
  main xs hxs c o hcr y
