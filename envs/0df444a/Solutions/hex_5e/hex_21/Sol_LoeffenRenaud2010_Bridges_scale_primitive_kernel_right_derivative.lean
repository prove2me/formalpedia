-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.scale_primitive_kernel_right_derivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:55:19.695476+00:00
-- url     : https://prove2.me/submissions/260330a4-e999-49de-91ec-b765ebef4add

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

open Set
set_option autoImplicit false

theorem solution (I W : ℝ → ℝ)
    (hI : ∀ t, HasDerivWithinAt I (W t) (Ici t) t)
    (x y c D : ℝ) (hW : HasDerivAt W D x) :
    HasDerivWithinAt (fun t => I (t+y)-I t-c*W t)
      (W (x+y)-W x-c*D) (Ici x) x := by
  have hh : HasDerivWithinAt (fun t => t+y) 1 (Ici x) x :=
    ((hasDerivAt_id x).add_const y).hasDerivWithinAt
  have hm : MapsTo (fun t => t+y) (Ici x) (Ici (x+y)) := by
    intro t ht
    change x+y ≤ t+y
    exact add_le_add_left (mem_Ici.mp ht) y
  have hd : HasDerivWithinAt (fun t => I (t+y)) (W (x+y)) (Ici x) x := by
    simpa [Function.comp_def] using (hI (x+y)).comp x hh hm
  exact (hd.sub (hI x)).sub (hW.const_mul c).hasDerivWithinAt
