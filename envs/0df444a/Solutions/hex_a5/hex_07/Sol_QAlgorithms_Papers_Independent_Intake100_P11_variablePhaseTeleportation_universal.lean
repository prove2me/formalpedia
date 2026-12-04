-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P11.variablePhaseTeleportation_universal
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:52:22.891565+00:00
-- url     : https://prove2.me/submissions/524da167-34af-41e5-bb61-51ae7d4299d5

import Definitions.hex_70.hex_13.Def_QAlgorithms_Papers_Independent_Intake100_P11
set_option maxHeartbeats 1200000
noncomputable section

open scoped Matrix BigOperators

open QAlgorithms.Papers.Independent.Intake100.P11

/-- PDF pp.6--7, Eq.(12) and following paragraph: arbitrary centered one-mode
symplectic action with adjustable nonlocal optical phase. This uses the source's
relaxed optical-coupling model, not fixed-coupling one-way computation. -/
theorem solution
    (A : Mat2) (hA : IsOneModeSymplectic A) :
    ∃ thetaPlus thetaMinus thetaIn : ℝ,
      0 < Real.cos thetaMinus ∧
      teleportationMatrix thetaPlus thetaMinus * quadratureRotationMatrix thetaIn = A := by
  have angle (x y : ℝ) (h : x^2+y^2=1) : ∃ u : ℝ, Real.cos u=x ∧ Real.sin u=y := by
    have hx : -1 ≤ x ∧ x ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg y, sq_nonneg (x+1), sq_nonneg (x-1)]
    have hr : Real.sqrt (1-x^2) = |y| := by
      rw [show 1-x^2=y^2 by linarith, Real.sqrt_sq_eq_abs]
    by_cases hy : 0 ≤ y
    · exact ⟨Real.arccos x, Real.cos_arccos hx.1 hx.2, by rw [Real.sin_arccos, hr, abs_of_nonneg hy]⟩
    · exact ⟨-Real.arccos x, by rw [Real.cos_neg, Real.cos_arccos hx.1 hx.2], by rw [Real.sin_neg, Real.sin_arccos, hr, abs_of_neg (lt_of_not_ge hy), neg_neg]⟩
  have transfer (p q s : ℝ) (h : p*p-q*s=1) : ∃ u v : ℝ, 0 < Real.cos v ∧
      teleportationMatrix u v = !![p,q;s,p] := by
    let v := Real.arctan ((q+s)/2)
    have hv : 0 < Real.cos v := Real.cos_arctan_pos _
    have ht : Real.sin v = ((q+s)/2)*Real.cos v := by
      apply (div_eq_iff hv.ne').mp
      rw [← Real.tan_eq_sin_div_cos]
      exact Real.tan_arctan _
    have hc := Real.sin_sq_add_cos_sq v
    rw [ht] at hc
    have hcircle : (p*Real.cos v)^2+((q-s)/2*Real.cos v)^2=1 := by
      linear_combination hc + (Real.cos v)^2*h
    obtain ⟨u,hu,hs⟩ := angle _ _ hcircle
    refine ⟨u,v,hv,?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [teleportationMatrix, hu, hs, ht] <;>
      field_simp [hv.ne'] <;> ring
  let a := A 0 0
  let b := A 0 1
  let c := A 1 0
  let d := A 1 1
  change a*d-b*c=1 at hA
  have align : ∃ f : ℝ, (a-d)*Real.cos f = (b+c)*Real.sin f := by
    by_cases h : b+c=0
    · exact ⟨Real.pi/2, by simp [h]⟩
    · let f := Real.arctan ((a-d)/(b+c))
      have hf := Real.cos_arctan_pos ((a-d)/(b+c))
      have ht : Real.sin f / Real.cos f = (a-d)/(b+c) := by
        rw [← Real.tan_eq_sin_div_cos]
        exact Real.tan_arctan _
      have he := (div_eq_div_iff (ne_of_gt hf) h).mp ht
      exact ⟨f, by linarith [he]⟩
  obtain ⟨f,hf⟩ := align
  let x := Real.cos f
  let y := Real.sin f
  change (a-d)*x=(b+c)*y at hf
  have hxy : y^2+x^2=1 := Real.sin_sq_add_cos_sq f
  have he : a*x-b*y = c*y+d*x := by linarith [hf]
  have hp : (a*x-b*y)*(a*x-b*y)-(a*y+b*x)*(c*x-d*y)=1 := by
    nth_rw 2 [he]
    linear_combination (y^2+x^2)*hA + hxy
  obtain ⟨u,v,hv,ht⟩ := transfer _ _ _ hp
  refine ⟨u,v,f,hv,?_⟩
  rw [ht]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [quadratureRotationMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    dsimp [a,b,c,d,x,y] at * <;> grind +ring
