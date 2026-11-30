-- Prove2me | solution 1 for APSCounting893.Main.finite_homotopy_product_degree
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T03:08:38.509444+00:00
-- url     : https://prove2.me/submissions/239519b4-3345-4c01-ba9a-59da04ce69cc

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
lemma finite_homotopy_product_degree_proof {R : Type} [CommRing R]
    (d : ℕ → ℕ) (N K : ℕ) (b : Polynomial R)
    (f : (j : ℕ) → Fin (∏ i : Fin (j+1),d i.val) → Polynomial R)
    (hPositive : ∀ k,k ≤ N → 0 < d k)
    (hBase : b.natDegree ≤ 1)
    (hFactor : ∀ j,j < N → ∀ t,(f j t).natDegree ≤ K) :
    let D : ℕ:=∏ i : Fin (N+1),d i.val
    (b^(∏ k∈Finset.range N,d (k+1))*
      ∏ j∈Finset.range N,
        (∏ t : Fin (∏ i : Fin (j+1),d i.val),f j t)^
          (∏ k∈Finset.Ico (j+2) (N+1),d k)).natDegree ≤
        D+N*(D^2*K) := by
  classical
  dsimp only
  let D : ℕ:=∏ i : Fin (N+1),d i.val
  have hD : D=∏ k∈Finset.range (N+1),d k:=Fin.prod_univ_eq_prod_range d (N+1)
  have hSubsetProduct (s : Finset ℕ) (hs : s ⊆ Finset.range (N+1)) :
      (∏ k∈s,d k) ≤ D := by
    rw [hD]
    apply Finset.prod_le_prod_of_subset_of_one_le' hs
    intro k hk hnot
    exact Nat.succ_le_of_lt (hPositive k (by have hh:=Finset.mem_range.mp hk;omega))
  have hBaseExponent : (∏ k∈Finset.range N,d (k+1)) ≤ D := by
    rw [hD,Finset.prod_range_succ']
    simpa only [Nat.mul_comm] using Nat.le_mul_of_pos_left (∏ k∈Finset.range N,d (k+1)) (hPositive 0 (by omega))
  have hBaseDegree : (b^(∏ k∈Finset.range N,d (k+1))).natDegree ≤ D :=
    Polynomial.natDegree_pow_le.trans
      ((Nat.mul_le_mul_left _ hBase).trans (by simpa using hBaseExponent))
  have hEach (j : ℕ) (hj : j∈Finset.range N) :
      ((∏ t : Fin (∏ i : Fin (j+1),d i.val),f j t)^
        (∏ k∈Finset.Ico (j+2) (N+1),d k)).natDegree ≤ D^2*K := by
    have hjN : j < N:=Finset.mem_range.mp hj
    have hCount : (∏ i : Fin (j+1),d i.val) ≤ D := by
      rw [Fin.prod_univ_eq_prod_range]
      exact hSubsetProduct _ (Finset.range_mono (by omega))
    have hSuffix : (∏ k∈Finset.Ico (j+2) (N+1),d k) ≤ D := by
      apply hSubsetProduct
      intro k hk
      exact Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
    have hInner :
        (∏ t : Fin (∏ i : Fin (j+1),d i.val),f j t).natDegree ≤
          (∏ i : Fin (j+1),d i.val)*K := by
      calc
        _ ≤ ∑ t : Fin (∏ i : Fin (j+1),d i.val),(f j t).natDegree :=
          Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ t : Fin (∏ i : Fin (j+1),d i.val),K :=
          Finset.sum_le_sum (fun t ht=>hFactor j hjN t)
        _ =_:=by simp
    calc
      _ ≤ (∏ k∈Finset.Ico (j+2) (N+1),d k)*
          (∏ t : Fin (∏ i : Fin (j+1),d i.val),f j t).natDegree :=
        Polynomial.natDegree_pow_le
      _ ≤ D*(D*K):=Nat.mul_le_mul hSuffix (hInner.trans (Nat.mul_le_mul_right K hCount))
      _ =D^2*K:=by simp only [pow_two,mul_assoc]
  have hProductDegree :
      (∏ j∈Finset.range N,
        (∏ t : Fin (∏ i : Fin (j+1),d i.val),f j t)^
          (∏ k∈Finset.Ico (j+2) (N+1),d k)).natDegree ≤ N*(D^2*K) := by
    calc
      _ ≤ ∑ j∈Finset.range N,
          ((∏ t : Fin (∏ i : Fin (j+1),d i.val),f j t)^
            (∏ k∈Finset.Ico (j+2) (N+1),d k)).natDegree :=Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ j∈Finset.range N,D^2*K:=Finset.sum_le_sum hEach
      _ =_:=by simp
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hBaseDegree hProductDegree)
end APSCounting893.Main
end Component_0

open APSCounting893.Main
theorem solution {R : Type} [CommRing R]
    (d : ℕ → ℕ) (N K : ℕ) (b : Polynomial R)
    (f : (j : ℕ) → Fin (∏ i : Fin (j+1),d i.val) → Polynomial R)
    (hPositive : ∀ k,k ≤ N → 0 < d k)
    (hBase : b.natDegree ≤ 1)
    (hFactor : ∀ j,j < N → ∀ t,(f j t).natDegree ≤ K) :
    let D : ℕ:=∏ i : Fin (N+1),d i.val
    (b^(∏ k∈Finset.range N,d (k+1))*
      ∏ j∈Finset.range N,
        (∏ t : Fin (∏ i : Fin (j+1),d i.val),f j t)^
          (∏ k∈Finset.Ico (j+2) (N+1),d k)).natDegree ≤
        D+N*(D^2*K) := by
  exact finite_homotopy_product_degree_proof d N K b f hPositive hBase hFactor
