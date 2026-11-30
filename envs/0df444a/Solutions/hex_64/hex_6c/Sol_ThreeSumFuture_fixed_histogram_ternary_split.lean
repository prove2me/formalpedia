-- Prove2me | solution 1 for ThreeSumFuture.fixed_histogram_ternary_split
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T23:30:37.96313+00:00
-- url     : https://prove2.me/submissions/e6c890e1-f76c-479f-8f56-163422d69b8b

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases

open scoped BigOperators

set_option maxHeartbeats 1800000

private theorem union_card_three {I : Type} [DecidableEq I] (A B C : Finset I)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    (A ∪ B ∪ C).card = A.card + B.card + C.card := by
  have hd : Disjoint (A ∪ B) C := Finset.disjoint_left.mpr (by
    intro i hi hc
    rcases Finset.mem_union.mp hi with ha | hb
    · exact Finset.disjoint_left.mp hAC ha hc
    · exact Finset.disjoint_left.mp hBC hb hc)
  rw [Finset.card_union_of_disjoint hd, Finset.card_union_of_disjoint hAB]

theorem solution {I : Type} [Fintype I] [DecidableEq I] (x : I → ℕ) (a1 a2 : ℕ)
    (hx : ∀ i, x i ≤ 4) (hrank : (∑ i, x i) = 2 * a1 + 4 * a2)
    (hlo : (∑ i, (x i - 2)) ≤ 2 * a2) (hhi : 2 * a2 ≤ ∑ i, x i / 2) :
    ∃ a b : I → ℕ,
      (∀ i, a i ≤ 2 ∧ b i ≤ 2 ∧ a i + b i = x i) ∧
      (Finset.univ.filter fun i => a i = 1).card = a1 ∧
      (Finset.univ.filter fun i => b i = 1).card = a1 ∧
      (Finset.univ.filter fun i => a i = 2).card = a2 ∧
      (Finset.univ.filter fun i => b i = 2).card = a2 := by
  let X (j : ℕ) := (Finset.univ : Finset I).filter fun i => x i = j
  let n (j : ℕ) := (X j).card
  have hX {i : I} {j : ℕ} : i ∈ X j ↔ x i = j := by simp [X]
  have hcount (j c : ℕ) : (∑ i, if x i = j then c else 0) = c * n j := by
    rw [← Finset.sum_filter]
    simp [X,n,Nat.mul_comm]
  have hRank : n 1 + 2*n 2 + 3*n 3 + 4*n 4 = 2*a1 + 4*a2 := by
    rw [← hrank]
    rw [show n 1 = 1*n 1 by simp]
    simp only [← hcount, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hi := hx i
    interval_cases hc : x i <;> simp [hc]
  have hLow : n 3 + 2*n 4 ≤ 2*a2 := by
    apply le_trans _ hlo
    rw [show n 3 = 1*n 3 by simp]
    simp only [← hcount, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hi := hx i
    interval_cases hc : x i <;> simp [hc]
  have hHigh : 2*a2 ≤ n 2 + n 3 + 2*n 4 := by
    apply hhi.trans
    rw [show n 2 = 1*n 2 by simp, show n 3 = 1*n 3 by simp]
    simp only [← hcount, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hi := hx i
    interval_cases hc : x i <;> simp [hc]
  let t := 2*a2 - (n 3 + 2*n 4)
  have ht : t ≤ n 2 := by dsimp [t]; omega
  have h2 : t + n 3 + 2*n 4 = 2*a2 := by dsimp [t]; omega
  have h1 : 2*(n 2-t) + n 1 + n 3 = 2*a1 := by omega
  obtain ⟨T,hTX,hT⟩ := Finset.exists_subset_card_eq (s:=X 2) ht
  obtain ⟨A2,hA2T,hA2⟩ := Finset.exists_subset_card_eq (s:=T)
    (show (t+1)/2 ≤ T.card by rw [hT]; omega)
  obtain ⟨A3,hA3X,hA3⟩ := Finset.exists_subset_card_eq (s:=X 3)
    (show n 3/2 ≤ (X 3).card by change n 3/2 ≤ n 3; omega)
  obtain ⟨A1,hA1X,hA1⟩ := Finset.exists_subset_card_eq (s:=X 1)
    (show n 1/2 ≤ (X 1).card by change n 1/2 ≤ n 1; omega)
  have dT {i} (hi : i ∈ T) : x i = 2 := hX.mp (hTX hi)
  have dA2 {i} (hi : i ∈ A2) : x i = 2 := dT (hA2T hi)
  have dA3 {i} (hi : i ∈ A3) : x i = 3 := hX.mp (hA3X hi)
  have dA1 {i} (hi : i ∈ A1) : x i = 1 := hX.mp (hA1X hi)
  let a (i : I) : ℕ :=
    if x i = 4 then 2 else if x i = 3 then if i ∈ A3 then 2 else 1
    else if x i = 2 then if i ∈ T then if i ∈ A2 then 2 else 0 else 1
    else if i ∈ A1 then 1 else 0
  let b (i : I) : ℕ :=
    if x i = 4 then 2 else if x i = 3 then if i ∈ A3 then 1 else 2
    else if x i = 2 then if i ∈ T then if i ∈ A2 then 0 else 2 else 1
    else if x i = 1 ∧ i ∉ A1 then 1 else 0
  have nA1 {i} (h : x i ≠ 1) : i ∉ A1 := fun hi => h (dA1 hi)
  have nA2 {i} (h : x i ≠ 2) : i ∉ A2 := fun hi => h (dA2 hi)
  have nA3 {i} (h : x i ≠ 3) : i ∉ A3 := fun hi => h (dA3 hi)
  have nT {i} (h : x i ≠ 2) : i ∉ T := fun hi => h (dT hi)
  have hvals (i : I) : a i ≤ 2 ∧ b i ≤ 2 ∧ a i + b i = x i := by
    have hi := hx i
    interval_cases hc : x i
    · simp [a,b,hc,nA1 (by omega : x i ≠ 1)]
    · by_cases h : i ∈ A1 <;> simp [a,b,hc,h]
    · by_cases h : i ∈ T <;> by_cases h' : i ∈ A2 <;> simp [a,b,hc,h,h']
    · by_cases h : i ∈ A3 <;> simp [a,b,hc,h]
    · simp [a,b,hc]
  have hA1s : (Finset.univ.filter fun i => a i = 1) = (X 2 \ T) ∪ (X 3 \ A3) ∪ A1 := by
    ext i
    have hi := hx i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff,Finset.mem_union,hX]
    interval_cases hc : x i
    · simp [a,hc,nA1 (by omega : x i ≠ 1)]
    · by_cases h : i ∈ A1 <;> simp [a,hc,h]
    · have hn := nA1 (by omega : x i ≠ 1)
      by_cases h : i ∈ T <;> by_cases h' : i ∈ A2 <;> simp [a,hc,h,h',hn]
    · have hn := nA1 (by omega : x i ≠ 1)
      by_cases h : i ∈ A3 <;> simp [a,hc,h,hn]
    · simp [a,hc,nA1 (by omega : x i ≠ 1)]
  have hB1s : (Finset.univ.filter fun i => b i = 1) = (X 2 \ T) ∪ A3 ∪ (X 1 \ A1) := by
    ext i
    have hi := hx i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff,Finset.mem_union,hX]
    interval_cases hc : x i
    · simp [b,hc,nA3 (by omega : x i ≠ 3)]
    · have hn := nA3 (by omega : x i ≠ 3)
      by_cases h : i ∈ A1 <;> simp [b,hc,h,hn]
    · have hn := nA3 (by omega : x i ≠ 3)
      by_cases h : i ∈ T <;> by_cases h' : i ∈ A2 <;> simp [b,hc,h,h',hn]
    · by_cases h : i ∈ A3 <;> simp [b,hc,h]
    · simp [b,hc,nA3 (by omega : x i ≠ 3)]
  have hA2s : (Finset.univ.filter fun i => a i = 2) = X 4 ∪ A3 ∪ A2 := by
    ext i
    have hi := hx i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,hX]
    interval_cases hc : x i
    · simp [a,hc,nA1 (by omega : x i ≠ 1),nA3 (by omega : x i ≠ 3),nA2 (by omega : x i ≠ 2)]
    · have hn2 := nA2 (by omega : x i ≠ 2)
      have hn3 := nA3 (by omega : x i ≠ 3)
      by_cases h : i ∈ A1 <;> simp [a,hc,h,hn2,hn3]
    · have hn := nA3 (by omega : x i ≠ 3)
      by_cases h : i ∈ A2
      · simp [a,hc,h,hA2T h,hn]
      · by_cases h' : i ∈ T <;> simp [a,hc,h,h',hn]
    · have hn := nA2 (by omega : x i ≠ 2)
      by_cases h : i ∈ A3 <;> simp [a,hc,h,hn]
    · simp [a,hc]
  have hB2s : (Finset.univ.filter fun i => b i = 2) =
      X 4 ∪ (X 3 \ A3) ∪ (T \ A2) := by
    ext i
    have hi := hx i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff,Finset.mem_union,hX]
    interval_cases hc : x i
    · simp [b,hc,nT (by omega : x i ≠ 2)]
    · have hn := nT (by omega : x i ≠ 2)
      by_cases h : i ∈ A1 <;> simp [b,hc,h,hn]
    · by_cases h : i ∈ T <;> by_cases h' : i ∈ A2 <;> simp [b,hc,h,h']
    · have hn := nT (by omega : x i ≠ 2)
      by_cases h : i ∈ A3 <;> simp [b,hc,h,hn]
    · simp [b,hc]
  have disj {A B : Finset I} {j k : ℕ} (hne : j ≠ k)
      (hA : ∀ i, i ∈ A → x i = j) (hB : ∀ i, i ∈ B → x i = k) :
      Disjoint A B := Finset.disjoint_left.mpr
    (fun i hi hj => hne ((hA i hi).symm.trans (hB i hj)))
  have dX (j : ℕ) (i : I) (hi : i ∈ X j) := hX.mp hi
  have rem {A B : Finset I} {j : ℕ}
      (hA : ∀ i, i ∈ A → x i = j) (i : I) (hi : i ∈ A \ B) : x i = j :=
    hA i (Finset.mem_sdiff.mp hi).1
  have kA1 := union_card_three (X 2 \ T) (X 3 \ A3) A1
    (disj (by decide) (rem (dX 2)) (rem (dX 3)))
    (disj (by decide) (rem (dX 2)) (fun _ h => dA1 h))
    (disj (by decide) (rem (dX 3)) (fun _ h => dA1 h))
  have kB1 := union_card_three (X 2 \ T) A3 (X 1 \ A1)
    (disj (by decide) (rem (dX 2)) (fun _ h => dA3 h))
    (disj (by decide) (rem (dX 2)) (rem (dX 1)))
    (disj (by decide) (fun _ h => dA3 h) (rem (dX 1)))
  have kA2 := union_card_three (X 4) A3 A2
    (disj (by decide) (dX 4) (fun _ h => dA3 h))
    (disj (by decide) (dX 4) (fun _ h => dA2 h))
    (disj (by decide) (fun _ h => dA3 h) (fun _ h => dA2 h))
  have kB2 := union_card_three (X 4) (X 3 \ A3) (T \ A2)
    (disj (by decide) (dX 4) (rem (dX 3)))
    (disj (by decide) (dX 4) (rem (fun _ h => dT h)))
    (disj (by decide) (rem (dX 3)) (rem (fun _ h => dT h)))
  rw [Finset.card_sdiff_of_subset hTX, Finset.card_sdiff_of_subset hA3X, hT, hA3, hA1] at kA1
  rw [Finset.card_sdiff_of_subset hTX, Finset.card_sdiff_of_subset hA1X, hT, hA3, hA1] at kB1
  rw [hA3,hA2] at kA2
  rw [Finset.card_sdiff_of_subset hA3X, Finset.card_sdiff_of_subset hA2T, hA3,hT,hA2] at kB2
  refine ⟨a,b,hvals,?_,?_,?_,?_⟩
  · rw [hA1s,kA1]; change n 2-t + (n 3-n 3/2) + n 1/2 = _; omega
  · rw [hB1s,kB1]; change n 2-t + n 3/2 + (n 1-n 1/2) = _; omega
  · rw [hA2s,kA2]; change n 4 + n 3/2 + (t+1)/2 = _; omega
  · rw [hB2s,kB2]; change n 4 + (n 3-n 3/2) + (t-(t+1)/2) = _; omega
