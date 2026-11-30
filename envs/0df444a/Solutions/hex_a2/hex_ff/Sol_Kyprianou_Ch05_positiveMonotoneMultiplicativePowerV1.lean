-- Prove2me | solution 1 for Kyprianou.Ch05.positiveMonotoneMultiplicativePowerV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T19:06:45.454745+00:00
-- url     : https://prove2.me/submissions/4691ee06-5080-4f1e-8f78-7108c988cb0a

import Theorems.hex_d2.hex_e0.Thm_Kyprianou_Ch05_monotoneAdditiveLinearV1
import Mathlib
open Filter Set
open scoped Topology
set_option autoImplicit false
/-- Positive monotone multiplicative functions bounded above by the identity are powers. -/
theorem solution (g : Real → Real) (hp : ∀ x, 0 < x → 0 < g x)
    (hm : MonotoneOn g (Ioi 0))
    (hmul : ∀ x y, 0 < x → 0 < y → g (x*y) = g x*g y)
    (hb : ∀ x, 1 ≤ x → g x ≤ x) :
    ∃ alpha ∈ Icc (0 : Real) 1, ∀ x, 0 < x → g x = x^alpha := by
  let f : Real → Real := fun t => Real.log (g (Real.exp t))
  have hadd (x y : Real) : f (x+y) = f x+f y := by
    dsimp [f]
    rw [Real.exp_add,hmul _ _ (Real.exp_pos _) (Real.exp_pos _),
      Real.log_mul (hp _ (Real.exp_pos _)).ne' (hp _ (Real.exp_pos _)).ne']
  have hmono : Monotone f := by
    intro x y hxy
    apply (Real.log_le_log_iff (hp _ (Real.exp_pos _)) (hp _ (Real.exp_pos _))).2
    exact hm (Real.exp_pos _) (Real.exp_pos _) (Real.exp_le_exp.mpr hxy)
  have hlin := Kyprianou.Ch05.monotoneAdditiveLinearV1 f hadd hmono
  have h0 : f 0 = 0 := by simpa using hlin 0
  have hα0 : 0 ≤ f 1 := h0 ▸ hmono (show (0 : Real) ≤ 1 by norm_num)
  have hα1 : f 1 ≤ 1 := by
    have hh := (Real.log_le_log_iff (hp _ (Real.exp_pos _)) (Real.exp_pos 1)).2
      (hb _ (Real.one_le_exp_iff.mpr zero_le_one))
    simpa [f,Real.log_exp] using hh
  refine ⟨f 1,⟨hα0,hα1⟩,?_⟩
  intro x hx
  have hh := hlin (Real.log x)
  change Real.log (g (Real.exp (Real.log x))) = Real.log x*f 1 at hh
  rw [Real.exp_log hx] at hh
  rw [Real.rpow_def_of_pos hx,← hh,Real.exp_log (hp x hx)]
