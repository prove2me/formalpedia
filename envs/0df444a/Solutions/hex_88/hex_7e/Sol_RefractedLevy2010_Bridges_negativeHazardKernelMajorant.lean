-- Prove2me | solution 1 for RefractedLevy2010.Bridges.negativeHazardKernelMajorant
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:40:56.883767+00:00
-- url     : https://prove2.me/submissions/529261a0-c524-4dff-a6e7-2caee40c0ae9

import Mathlib

open MeasureTheory Set Filter
open scoped NNReal
noncomputable section

theorem solution (W : ℝ → ℝ) (hWn : ∀ z,0≤W z) (hWmon : Monotone W)
    (hW0 : ∀ z<0,W z=0)
    (a b r : ℝ) (ha : 0<a) (hab : a≤b) (hr : 0<r) (K : ℝ≥0)
    (hLip : LipschitzOnWith K W (Icc (a/2) b)) :
    ∃ C : ℝ,0≤C ∧ ∀ x∈Icc a b,∀ y>0,
      |Real.exp (-r*y)*W x-W (x-y)| ≤ C*(Real.exp (-r*y)-Real.exp (-(r+1)*y)) := by
  let E (y : ℝ) := Real.exp (-r*y)
  let M := W b
  let S := a/2
  let U := Real.exp (r*b)
  let c := 1-Real.exp (-S)
  let C₁ := (r*M+(K:ℝ))*Real.exp ((r+1)*S)
  let C₂ := M*(1+U)/c
  have hm : 0≤M := hWn _
  have hs : 0<S := by dsimp [S]; positivity
  have hc : 0<c := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs))
  have hC₁ : 0≤C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0≤C₂ := by dsimp only [C₂,U]; positivity
  refine ⟨max C₁ C₂,hC₁.trans (le_max_left _ _),?_⟩
  intro x hx y hy
  have hE : (Real.exp (-r*y)-Real.exp (-(r+1)*y))=E y*(1-Real.exp (-y)) := by
    unfold E
    rw [mul_sub,mul_one,← Real.exp_add]
    congr 2 <;> ring
  have hEn : 0≤E y*(1-Real.exp (-y)) :=
    mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy.le)))
  rw [hE]
  have hmX : W x ≤ M := hWmon hx.2
  have hEat : E y≤1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) hy.le)
  by_cases hys : y ≤ S
  · have hxS : x∈Icc S b := ⟨by dsimp [S]; linarith [hx.1],hx.2⟩
    have hyS : x-y∈Icc S b := ⟨by dsimp [S] at hys ⊢; linarith [hx.1],by linarith [hx.2]⟩
    have hLip' := hLip.dist_le_mul x hxS (x-y) hyS
    simp only [Real.dist_eq,show x-(x-y)=y by ring,abs_of_pos hy] at hLip'
    have hrY : 1-E y ≤ r*y := by
      have H := Real.add_one_le_exp (-r*y)
      change 1-Real.exp (-r*y)≤r*y
      linarith
    have hg : |E y*W x-W (x-y)| ≤ (r*M+(K:ℝ))*y := by
      rw [show E y*W x-W (x-y)=(W x-W (x-y))-(1-E y)*W x by ring]
      have hb' : |(1-E y)*W x|≤(r*y)*M := by
        rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hEat) (hWn _))]
        exact mul_le_mul hrY hmX (hWn _) (mul_nonneg hr.le hy.le)
      exact (abs_sub _ _).trans ((add_le_add hLip' hb').trans_eq (by ring))
    have haE : y*Real.exp (-y) ≤ 1-Real.exp (-y) := by
      have H := mul_le_mul_of_nonneg_right (Real.add_one_le_exp y) (Real.exp_nonneg (-y))
      rw [← Real.exp_add,add_neg_cancel,Real.exp_zero,add_mul,one_mul] at H
      linarith
    have hExp : Real.exp (-(r+1)*S) ≤ Real.exp (-(r+1)*y) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hys (by positivity : 0≤r+1)])
    have H : y*Real.exp (-(r+1)*S) ≤ E y*(1-Real.exp (-y)) := by
      calc
        _ ≤ y*Real.exp (-(r+1)*y) := mul_le_mul_of_nonneg_left hExp hy.le
        _ = E y*(y*Real.exp (-y)) := by unfold E; rw [← mul_assoc,mul_comm (Real.exp (-r*y)) y,mul_assoc,← Real.exp_add]; congr 2 <;> ring
        _ ≤ _ := mul_le_mul_of_nonneg_left haE (Real.exp_nonneg _)
    have hCy : y ≤ Real.exp ((r+1)*S)*(E y*(1-Real.exp (-y))) := by
      have h := mul_le_mul_of_nonneg_left H (Real.exp_nonneg ((r+1)*S))
      have heq : Real.exp ((r+1)*S)*(y*Real.exp (-(r+1)*S))=y := by
        rw [← mul_assoc,mul_comm (Real.exp ((r+1)*S)) y,mul_assoc,← Real.exp_add]
        simp only [show (r+1)*S+ -(r+1)*S=0 by ring,Real.exp_zero,mul_one]
      rwa [heq] at h
    refine hg.trans ((mul_le_mul_of_nonneg_left hCy (by positivity : 0≤r*M+(K:ℝ))).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hEn
  · have hsy : S<y := lt_of_not_ge hys
    have hCy : c ≤ 1-Real.exp (-y) := by
      dsimp [c]
      exact sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) _
    have hY : W (x-y) ≤ E y*(U*M) := by
      by_cases H : b<y
      · rw [hW0 _ (by linarith [hx.2])]
        positivity
      · have H' : 1≤E y*U := by
          rw [show E y*U=Real.exp (r*(b-y)) by dsimp [E,U]; rw [← Real.exp_add]; congr 1; ring]
          exact Real.one_le_exp_iff.mpr (mul_nonneg hr.le (sub_nonneg.mpr (le_of_not_gt H)))
        apply (hWmon (by linarith [hx.2] : x-y≤b)).trans
        calc
          M ≤ (E y*U)*M := le_mul_of_one_le_left hm H'
          _ = _ := by ring
    have HG : |E y*W x-W (x-y)|≤E y*(M*(1+U)) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hWn _)),abs_of_nonneg (hWn _)]
      have hy₁ := mul_le_mul_of_nonneg_left hmX (Real.exp_nonneg (-r*y))
      linarith only [hY,hy₁,show E y*(M*(1+U))=E y*M+E y*(U*M) by ring]
    have ht' : M*(1+U)≤C₂*(1-Real.exp (-y)) := by
      refine (show M*(1+U)=C₂*c from (div_mul_cancel₀ _ hc.ne').symm).le.trans
        (mul_le_mul_of_nonneg_left hCy hC₂)
    refine HG.trans ((mul_le_mul_of_nonneg_left ht' (Real.exp_nonneg _)).trans ?_)
    rw [show E y*(C₂*(1-Real.exp (-y)))=C₂*(E y*(1-Real.exp (-y))) by ring]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hEn
