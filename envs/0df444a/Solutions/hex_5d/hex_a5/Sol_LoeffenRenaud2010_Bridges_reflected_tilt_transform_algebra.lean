-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.reflected_tilt_transform_algebra
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T10:18:29.563556+00:00
-- url     : https://prove2.me/submissions/ba071529-294c-49c1-8558-799fe93d435b

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open MeasureTheory Set Kyprianou.Ch08
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (p θ b x d : ℝ) (hd : d ≠ 0) :
    let V := tiltedScale θ W
    let Z := Zscale p V
    let A := fun y => Real.exp (θ*y) * Z y
    Real.exp (θ*b) * (Real.exp (-θ*(b-x)) *
      (Z x - V x * (p*V b + θ*Z b)/(Real.exp (-θ*b)*d))) =
      A x - W x * (p*W b + θ*A b)/d := by
  dsimp only
  have h (y : ℝ) : Real.exp (θ*y) * Real.exp (-θ*y) = 1 := by
    rw [← Real.exp_add,show θ*y + -θ*y = 0 by ring,Real.exp_zero]
  have hb : Real.exp (θ*b) * Real.exp (-θ*(b-x)) = Real.exp (θ*x) := by
    rw [← Real.exp_add,show θ*b + -θ*(b-x) = θ*x by ring]
  rw [← mul_assoc,hb,mul_sub]
  let V := tiltedScale θ W
  let Z := Zscale p V
  change Real.exp (θ*x)*Z x - Real.exp (θ*x)*(V x*(p*V b+θ*Z b)/(Real.exp (-θ*b)*d)) =
    Real.exp (θ*x)*Z x - W x*(p*W b+θ*(Real.exp (θ*b)*Z b))/d
  have hV : Real.exp (θ*x)*V x = W x := by
    change Real.exp (θ*x)*(Real.exp (-θ*x)*W x) = W x
    rw [← mul_assoc,h x,one_mul]
  have hM : p*V b+θ*Z b = Real.exp (-θ*b)*(p*W b+θ*(Real.exp (θ*b)*Z b)) := by
    change p*(Real.exp (-θ*b)*W b)+θ*Z b = _
    rw [show Real.exp (-θ*b)*(p*W b+θ*(Real.exp (θ*b)*Z b)) =
        p*(Real.exp (-θ*b)*W b)+θ*Z b*(Real.exp (θ*b)*Real.exp (-θ*b)) by ring,
      h b,mul_one]
  rw [← mul_div_assoc,← mul_assoc,hV,hM]
  field_simp [hd,(Real.exp_pos (-θ*b)).ne']
  <;> ring
