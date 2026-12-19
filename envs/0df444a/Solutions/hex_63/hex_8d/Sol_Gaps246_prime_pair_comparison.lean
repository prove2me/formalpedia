-- Prove2me | solution 1 for Gaps246.prime_pair_comparison
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T06:37:26.267958+00:00
-- url     : https://prove2.me/submissions/93b0fc71-3305-4af9-ba38-e1d5a94cc682

import Definitions.hex_82.hex_8e.Def_PG246_PrimePairs
import Definitions.hex_26.hex_02.Def_PG246_EnlargedWeights
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_65.hex_9e.Def_PG246_SieveSums
import Definitions.hex_07.hex_95.Def_PG246_Distribution
import Definitions.hex_b6.hex_b1.Def_PG246_Simplex
open PrimeGaps Finset Gaps246 MeasureTheory
open scoped PrimeGaps.sieveModulus
open PG246Weights
set_option maxHeartbeats 1500000 in
theorem solution {k N : ℕ} (h : Fin k → ℕ) (v : ZMod (W N)) (δ θ ε : ℝ)
    (F : EuclideanSpace ℝ (Fin k) → ℝ)
    (hr : ⌊radius N δ θ ^ (1+ε)⌋₊ ≤ N) (C : ℝ)
    (hc : ∀ m : Fin k, ∀ d ∈ shortDomain N δ θ ε m, ∀ e ∈ primeDomain N δ θ ε m,
      |pairCoeff N δ θ ε m F d e| ≤ C) :
    primeMain k N δ θ ε F - C * primeError h N v δ θ ε ≤
      S₂ h (lambdaEps k N δ θ ε F) N v := by
  classical
  let L := lambdaEps k N δ θ ε F
  let D := PG246Weights.domain k N δ θ ε
  have inside (r) (hr' : r ∈ D) (i) : 1 ≤ r i ∧ r i ≤ N := by
    unfold D PG246Weights.domain tuples at hr'
    have h' := mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp (mem_filter.mp hr').1).1 i)
    exact ⟨h'.1,h'.2.trans hr⟩
  have down (r) (hr' : r ∈ D) (d : Fin k → ℕ) (hd : ∀ i, d i ∣ r i) : d ∈ D := by
    unfold D PG246Weights.domain tuples at hr' ⊢
    obtain ⟨hr', hcop, hsq⟩ := mem_filter.mp hr'
    obtain ⟨hp, hb⟩ := mem_filter.mp hr'
    have hdr : ∏ i, d i ∣ ∏ i, r i := prod_dvd_prod_of_dvd _ _ fun i _ => hd i
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_, (Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) hdr).trans hb⟩,
      hcop.coprime_dvd_left hdr, hsq.squarefree_of_dvd hdr⟩
    refine Fintype.mem_piFinset.mpr fun i => ?_
    have hi := mem_Icc.mp (Fintype.mem_piFinset.mp hp i)
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (hd i) hi.1, (Nat.le_of_dvd hi.1 (hd i)).trans hi.2⟩
  let X := (Ioc N (2*N)).filter (fun n : ℕ => (n : ZMod (W N)) = v)
  have each (m : Fin k) :
      ∑ d ∈ shortDomain N δ θ ε m, ∑ e ∈ primeDomain N δ θ ε m,
        pairCoeff N δ θ ε m F d e * primeHits h N v m d e ≤ S₂m h L N v m := by
    let B := shortDomain N δ θ ε m
    let A := primeDomain N δ θ ε m
    let b := retained N δ θ ε m F
    let Y := X.filter (fun n => (n+h m).Prime)
    let dv := fun (n : ℕ) (d : Fin k → ℕ) => ∀ i, d i ∣ n + h i
    have ba : B ⊆ A := filter_subset _ _
    have eq (n) (hn : n ∈ Y) :
        weight h L n = (∑ e ∈ A, if dv n e then L e else 0)^2 := by
      have hn' := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hn).1).1).1
      have hp := (mem_filter.mp hn).2
      unfold weight
      rw [← sum_filter]
      congr 1
      symm
      apply sum_subset
      · intro d hd
        exact Fintype.mem_piFinset.mpr fun i => Nat.mem_divisors.mpr
          ⟨(mem_filter.mp hd).2 i, by omega⟩
      · intro d hd hne
        have hv : dv n d := fun i => (Nat.mem_divisors.mp (Fintype.mem_piFinset.mp hd i)).1
        unfold L lambdaEps
        apply mul_eq_zero_of_right
        apply sum_eq_zero
        intro r hr'
        obtain ⟨hr',hdv⟩ := mem_filter.mp hr'
        have hd' := down r hr' d hdv
        exfalso
        apply hne
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨hd',?_⟩,hv⟩
        rcases (Nat.dvd_prime hp).mp (hv m) with h1|h1
        · exact h1
        · have := (inside d hd' m).2
          omega
    let a := fun n => ∑ e ∈ A, if dv n e then L e else 0
    let t := fun n => ∑ e ∈ B, if dv n e then b e else 0
    have expand (n : ℕ) :
        (∑ d ∈ B, ∑ e ∈ A, if ∀ i, Nat.lcm (d i) (e i) ∣ n+h i
          then pairCoeff N δ θ ε m F d e else 0) = t n * (2*a n - t n) := by
      have tmp : 2*a n - t n = ∑ e ∈ A, if dv n e then
          2*L e - (if e ∈ B then b e else 0) else 0 := by
        have ht : t n = ∑ e ∈ A, if e ∈ B then (if dv n e then b e else 0) else 0 := by
          rw [← sum_filter, filter_mem_eq_inter,inter_eq_right.mpr ba]
        unfold a
        rw [ht, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun e _ => ?_
        by_cases h1 : dv n e <;> by_cases h2 : e ∈ B <;> simp [h1,h2]
      rw [tmp]
      unfold t
      rw [sum_mul]
      refine sum_congr rfl fun d _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun e _ => ?_
      have iff : (∀ i, Nat.lcm (d i) (e i) ∣ n+h i) ↔ dv n d ∧ dv n e := by
        simp only [dv,Nat.lcm_dvd_iff,forall_and]
      rw [if_congr iff rfl rfl]
      by_cases h1 : dv n d <;> by_cases h2 : dv n e <;> simp [h1,h2,pairCoeff,b,L,B]
    calc
      _ = ∑ d ∈ B, ∑ e ∈ A, ∑ n ∈ Y,
          if ∀ i, Nat.lcm (d i) (e i) ∣ n+h i then pairCoeff N δ θ ε m F d e else 0 := by
        refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
        rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
        unfold Y X primeHits
        simp only [filter_filter,and_assoc]
      _ = ∑ n ∈ Y, t n * (2*a n - t n) := by
        simp_rw [← expand]
        rw [sum_comm (s := Y)]
        refine sum_congr rfl fun d _ => sum_comm
      _ ≤ ∑ n ∈ Y, weight h L n := by
        refine sum_le_sum fun n hn => ?_
        rw [eq n hn]
        change _ ≤ (a n)^2
        nlinarith [sq_nonneg (a n - t n)]
      _ = _ := by simp [S₂m,Y,X,sum_filter,ite_mul]
  rw [← sum_S₂m_eq_S₂]
  unfold primeMain primeError
  simp only [mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun m _ => le_trans ?_ (each m)
  refine sum_le_sum fun d hd => sum_le_sum fun e he => ?_
  rw [sub_le_comm,← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_sub_comm]
  exact mul_le_mul_of_nonneg_right (hc m d hd e he) (abs_nonneg _)
