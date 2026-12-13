-- Prove2me | solution 1 for RefractedLevy2010.Bridges.creepingBudgetFromHazardOperator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:42:06.775792+00:00
-- url     : https://prove2.me/submissions/129a3ea5-8eae-481d-988d-8d18f32ffe73

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped ENNReal
noncomputable section

theorem solution (W V : ℝ → ℝ) (q δ b r x a k : ℝ)
    (I : ℝ) (hc : tailLaplace (deriv W) r b ≠ 0)
    (hW : IntervalIntegrable (fun z => V (x-z)*W z) volume b x)
    (hD : IntervalIntegrable (fun z => V (x-z)*deriv W z) volume b x)
    (hDD : IntervalIntegrable (fun z => k*(V (x-z)*iteratedDeriv 2 W z)) volume b x)
    (hTr : IntegrableOn (fun z => Real.exp (-r*z)*W z) (Ioi b))
    (hDr : IntegrableOn (fun z => Real.exp (-r*z)*deriv W z) (Ioi b))
    (hDDr : IntegrableOn (fun z => k*(Real.exp (-r*z)*iteratedDeriv 2 W z)) (Ioi b))
    (hHazard : I =
      (Z W q x-a*W x-k*deriv W x) +
      δ*(∫ z in b..x,V (x-z)*(q*W z-a*deriv W z-k*iteratedDeriv 2 W z)) -
      w W V δ b x 0 / tailLaplace (deriv W) r b *
        tailLaplace (fun z => q*W z-a*deriv W z-k*iteratedDeriv 2 W z) r b) :
    z W V q δ b x - q*tailLaplace W r b/tailLaplace (deriv W) r b*w W V δ b x 0-I =
      k*(deriv W x+δ*(∫ z in b..x,V (x-z)*iteratedDeriv 2 W z) -
        tailLaplace (iteratedDeriv 2 W) r b/tailLaplace (deriv W) r b*w W V δ b x 0) := by
  have hLin : (∫ z in b..x,V (x-z)*(q*W z-a*deriv W z-k*iteratedDeriv 2 W z)) =
      q*(∫ z in b..x,V (x-z)*W z)-a*(∫ z in b..x,V (x-z)*deriv W z)-
        k*(∫ z in b..x,V (x-z)*iteratedDeriv 2 W z) := by
    simp_rw [mul_sub,show ∀ z,V (x-z)*(q*W z)=q*(V (x-z)*W z) by intro; ring,
      show ∀ z,V (x-z)*(a*deriv W z)=a*(V (x-z)*deriv W z) by intro; ring,
      show ∀ z,V (x-z)*(k*iteratedDeriv 2 W z)=k*(V (x-z)*iteratedDeriv 2 W z) by intro; ring]
    rw [intervalIntegral.integral_sub ((hW.const_mul q).sub (hD.const_mul a)) hDD,
      intervalIntegral.integral_sub (hW.const_mul q) (hD.const_mul a)]
    simp only [intervalIntegral.integral_const_mul]
  have hT : tailLaplace (fun z => q*W z-a*deriv W z-k*iteratedDeriv 2 W z) r b =
      q*tailLaplace W r b-a*tailLaplace (deriv W) r b-k*tailLaplace (iteratedDeriv 2 W) r b := by
    unfold tailLaplace
    simp_rw [mul_sub,show ∀ z,Real.exp (-r*z)*(q*W z)=q*(Real.exp (-r*z)*W z) by intro; ring,
      show ∀ z,Real.exp (-r*z)*(a*deriv W z)=a*(Real.exp (-r*z)*deriv W z) by intro; ring,
      show ∀ z,Real.exp (-r*z)*(k*iteratedDeriv 2 W z)=k*(Real.exp (-r*z)*iteratedDeriv 2 W z) by intro; ring]
    have H := integral_sub ((hTr.const_mul q).sub (hDr.const_mul a)) hDDr
    simp only [Pi.sub_apply] at H
    rw [H,integral_sub (hTr.const_mul q) (hDr.const_mul a)]
    simp only [integral_const_mul]
  rw [hHazard,hLin,hT]
  let D := tailLaplace (deriv W) r b
  let R := tailLaplace W r b
  let B := tailLaplace (iteratedDeriv 2 W) r b
  let z₀ := Z W q x
  let J := (∫ z in b..x,V (x-z)*W z)
  let L := (∫ z in b..x,V (x-z)*deriv W z)
  let S := (∫ z in b..x,V (x-z)*iteratedDeriv 2 W z)
  have hw : w W V δ b x 0=W x+δ*L := by simp [w,L]
  have hz : z W V q δ b x=z₀+δ*q*J := rfl
  rw [hw,hz]
  change z₀+δ*q*J-q*R/D*(W x+δ*L)-
    (z₀-a*W x-k*deriv W x+δ*(q*J-a*L-k*S)-(W x+δ*L)/D*(q*R-a*D-k*B))=
    k*(deriv W x+δ*S-B/D*(W x+δ*L))
  have hd : D≠0 := hc
  field_simp
  ring
