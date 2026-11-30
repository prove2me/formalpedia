-- Prove2me | solution 1 for APSCounting893.Main.implicit_root_numerator_degree
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T01:16:48.11953+00:00
-- url     : https://prove2.me/submissions/45734e17-60b8-4ccb-ba1f-334ad350a9ae

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
open MvPolynomial
namespace APSCounting893.Main
lemma totalDegree_pderiv_lt {K : Type*} [CommRing K] [IsDomain K] {ι : Type*}
    (p : MvPolynomial (ι) K) (i : ι) (h : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  classical
  have hs (e : ι →₀ ℕ) (he : e ∈ (pderiv i p).support) :
      e.sum (fun _ k => k) + 1 ≤ p.totalDegree := by
    have hcoef := MvPolynomial.mem_support_iff.mp he
    rw [MvPolynomial.coeff_pderiv] at hcoef
    have hq : p.coeff (e + Finsupp.single i 1) ≠ 0 :=
      fun hz => hcoef (by rw [hz, zero_mul])
    have hh := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hq)
    have heq : (e + Finsupp.single i 1).sum (fun _ k => k) = e.sum (fun _ k => k) + 1 := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
      simp
    rwa [heq] at hh
  have hd : 0 < p.totalDegree := by
    obtain ⟨e, he⟩ := MvPolynomial.support_nonempty.mpr h
    have hh := hs e he
    omega
  have hb : (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
    rw [MvPolynomial.totalDegree]
    apply Finset.sup_le
    intro e he
    have hh := hs e he
    omega
  omega

end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace APSCounting893.Main

lemma polynomial_matrix_det_degree {K : Type} [CommRing K] {σ : Type} {r : ℕ}
    (A : Matrix (Fin r) (Fin r) (MvPolynomial σ K)) (D : ℕ)
    (hA : ∀ i j,(A i j).totalDegree ≤ D) : A.det.totalDegree ≤ r*D := by
  classical
  rw [Matrix.det_apply]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro e he
  change (((Equiv.Perm.sign e : ℤ) • ∏ i,A (e i) i)).totalDegree ≤ _
  apply (MvPolynomial.totalDegree_smul_le _ _).trans
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  calc
    (∑ i : Fin r,(A (e i) i).totalDegree) ≤ ∑ _i : Fin r,D := Finset.sum_le_sum (fun i hi => hA _ _)
    _ = r*D := by simp

end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
lemma implicit_root_numerator_degree_proof {n : ℕ}
    (P : Fin n → MvPolynomial (Fin (n+1)) ℚ) (i : Fin n)
    (b : Fin n → ℕ) (d N : ℕ)
    (hP : ∀ j,(P j).totalDegree ≤ d+1)
    (hB : (∑ j : Fin n,b j) ≤ 2*N) :
    let Delta:=(Matrix.of (fun j k : Fin n=>MvPolynomial.pderiv k.succ (P j))).det
    let R:=MvPolynomial.X i.succ*(∏ j : Fin n,(P j-MvPolynomial.X j.succ)^(b j))*Delta
    R.totalDegree ≤ 1+2*N*(d+1)+n*d ∧
      ∀ e∈R.support,∀ k,e k < 2+2*N*(d+1)+n*d := by
  classical
  dsimp only
  let Delta:=(Matrix.of (fun j k : Fin n=>MvPolynomial.pderiv k.succ (P j))).det
  have hDeriv (j k : Fin n) : (MvPolynomial.pderiv k.succ (P j)).totalDegree ≤ d := by
    by_cases hz : MvPolynomial.pderiv k.succ (P j)=0
    · simp only [hz,MvPolynomial.totalDegree_zero,Nat.zero_le]
    · have hh:=totalDegree_pderiv_lt (P j) k.succ hz
      have hj:=hP j
      omega
  have hDelta : Delta.totalDegree ≤ n*d :=
    polynomial_matrix_det_degree (Matrix.of (fun j k : Fin n=>MvPolynomial.pderiv k.succ (P j))) d hDeriv
  have hDifference (j : Fin n) : (P j-MvPolynomial.X j.succ).totalDegree ≤ d+1 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le (hP j) (by simp))
  have hProduct : (∏ j : Fin n,(P j-MvPolynomial.X j.succ)^(b j)).totalDegree ≤
      2*N*(d+1) := by
    apply (MvPolynomial.totalDegree_finsetProd Finset.univ
      (fun j : Fin n=>(P j-MvPolynomial.X j.succ)^(b j))).trans
    calc
      (∑ j : Fin n,((P j-MvPolynomial.X j.succ)^(b j)).totalDegree) ≤
          ∑ j : Fin n,b j*(d+1) :=
        Finset.sum_le_sum (f:=fun j : Fin n=>((P j-MvPolynomial.X j.succ)^(b j)).totalDegree)
          (g:=fun j : Fin n=>b j*(d+1)) (fun j hj=>(MvPolynomial.totalDegree_pow _ _).trans
          (Nat.mul_le_mul_left (b j) (hDifference j)))
      _=(∑ j : Fin n,b j)*(d+1) := (Finset.sum_mul _ _ _).symm
      _ ≤ 2*N*(d+1) := Nat.mul_le_mul_right _ hB
  have hR : (MvPolynomial.X i.succ*(∏ j : Fin n,(P j-MvPolynomial.X j.succ)^(b j))*Delta).totalDegree ≤
      1+2*N*(d+1)+n*d := by
    apply (MvPolynomial.totalDegree_mul _ _).trans
    have hLeft:=MvPolynomial.totalDegree_mul
      (MvPolynomial.X i.succ : MvPolynomial (Fin (n+1)) ℚ)
      (∏ j : Fin n,(P j-MvPolynomial.X j.succ)^(b j))
    rw [MvPolynomial.totalDegree_X] at hLeft
    omega
  refine ⟨hR,?_⟩
  intro e he k
  have hk:=(MvPolynomial.le_degreeOf_of_mem_support k he).trans
    ((MvPolynomial.degreeOf_le_totalDegree _ k).trans hR)
  omega
end APSCounting893.Main
end Component_2

open APSCounting893.Main
theorem solution {n : ℕ}
    (P : Fin n → MvPolynomial (Fin (n+1)) ℚ) (i : Fin n)
    (b : Fin n → ℕ) (d N : ℕ)
    (hP : ∀ j,(P j).totalDegree ≤ d+1)
    (hB : (∑ j : Fin n,b j) ≤ 2*N) :
    let Delta:=(Matrix.of (fun j k : Fin n=>MvPolynomial.pderiv k.succ (P j))).det
    let R:=MvPolynomial.X i.succ*(∏ j : Fin n,(P j-MvPolynomial.X j.succ)^(b j))*Delta
    R.totalDegree ≤ 1+2*N*(d+1)+n*d ∧
      ∀ e∈R.support,∀ k,e k < 2+2*N*(d+1)+n*d := by
  exact implicit_root_numerator_degree_proof P i b d N hP hB
