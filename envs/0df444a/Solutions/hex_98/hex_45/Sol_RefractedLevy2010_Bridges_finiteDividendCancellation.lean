-- Prove2me | solution 1 for RefractedLevy2010.Bridges.finiteDividendCancellation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:43:23.073909+00:00
-- url     : https://prove2.me/submissions/afc2a499-94c2-4cdf-b84c-46764642b711

import Mathlib

open Finset
open scoped BigOperators
noncomputable section

theorem solution {ι κ : Type*} [Fintype ι] [Fintype κ]
    (D θ : ι → ℝ) (E ρ : κ → ℝ) (δ q F b x : ℝ)
    (hδ : δ ≠ 0) (hDiff : ∀ i j,θ i ≠ ρ j)
    (hRoot : ∀ i,δ*θ i*(∑ j,E j/(ρ j-θ i))=1)
    (hZero : ∑ j,E j/ρ j = 1/q) :
    ( (∑ i,D i*Real.exp (θ i*x)) + δ * ∑ j,∑ i,
      E j*D i*θ i*(Real.exp (θ i*x)-Real.exp (θ i*b)*Real.exp (ρ j*(x-b)))/(θ i-ρ j))/F -
      δ * ∑ j,E j/ρ j*(Real.exp (ρ j*(x-b))-1) =
    δ/q+δ*∑ j,((∑ i,E j/(ρ j-θ i)*D i*θ i*Real.exp (θ i*b))/F-E j/ρ j)*
      Real.exp (ρ j*(x-b)) := by
  let K (j : κ) (i : ι) := E j/(ρ j-θ i)*D i*θ i
  let S (t : ℝ) := ∑ i,D i*Real.exp (θ i*t)
  let A (j : κ) := Real.exp (ρ j*(x-b))
  let B (j : κ) := ∑ i,K j i*Real.exp (θ i*b)
  have hK (i : ι) : δ*(∑ j,K j i)=D i := by
    have H : ∑ j,K j i = (∑ j,E j/(ρ j-θ i))*D i*θ i := by
      simp only [K,sum_mul]
    rw [H]
    calc
      _ = (δ*θ i*(∑ j,E j/(ρ j-θ i)))*D i := by ring
      _ = D i := by rw [hRoot,one_mul]
  have hC : δ*(∑ j,∑ i,K j i*Real.exp (θ i*x)) = S x := by
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_mul,← mul_assoc,hK]
  have hC' (j : κ) (i : ι) : E j*D i*θ i*
      (Real.exp (θ i*x)-Real.exp (θ i*b)*A j)/(θ i-ρ j) =
      K j i*Real.exp (θ i*b)*A j-K j i*Real.exp (θ i*x) := by
    dsimp only [K]
    rw [show θ i-ρ j=-(ρ j-θ i) by ring,div_neg]
    ring
  change (S x+δ*∑ j,∑ i,E j*D i*θ i*(Real.exp (θ i*x)-Real.exp (θ i*b)*A j)/(θ i-ρ j))/F-
    δ*∑ j,E j/ρ j*(A j-1)=δ/q+δ*∑ j,(B j/F-E j/ρ j)*A j
  simp_rw [hC', Finset.sum_sub_distrib, ← Finset.sum_mul]
  change (S x+δ*((∑ j,B j*A j)-(∑ j,∑ i,K j i*Real.exp (θ i*x))))/F -
    δ*∑ j,E j/ρ j*(A j-1)=_
  rw [mul_sub,hC]
  simp only [mul_sub,sub_mul,mul_one,Finset.sum_sub_distrib,div_eq_mul_inv]
  have hr : (∑ j,B j*F⁻¹*A j)=F⁻¹*∑ j,B j*A j := by
    simp only [Finset.mul_sum,mul_assoc]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hz : (∑ j,E j*(ρ j)⁻¹)=q⁻¹ := by simpa only [div_eq_mul_inv,one_mul] using hZero
  rw [hr,hz]
  ring
