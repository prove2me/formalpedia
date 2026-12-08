-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.reflected_transform_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T10:18:50.753563+00:00
-- url     : https://prove2.me/submissions/bc366d7a-a96c-422d-968d-e5f6b7ed50c4

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Ring

open Set
set_option autoImplicit false

theorem solution (A B ψ : ℝ → ℝ) (q wx wb d zA zB m : ℝ)
    (hψ0 : ψ 0 = 0)
    (hψ : HasDerivWithinAt ψ m (Ici 0) 0)
    (hA : HasDerivWithinAt A zA (Ici 0) 0)
    (hB : HasDerivWithinAt B zB (Ici 0) 0) :
    (A 0 - wx*((q-ψ 0)*wb+0*B 0)/d = A 0 - wx*(q*wb)/d) ∧
    HasDerivWithinAt
      (fun r : ℝ => A r - wx*((q-ψ r)*wb + r*B r)/d)
      (zA - wx*((-m)*wb+B 0)/d) (Ici 0) 0 := by
  constructor
  · simp [hψ0]
  have H := ((hψ.const_sub q).mul_const wb).add
    (((hasDerivAt_id (0 : ℝ)).hasDerivWithinAt (s:=Ici 0)).fun_mul hB)
  have HI := hA.sub ((H.const_mul wx).div_const d)
  have hh : (A - fun x => wx*((q-ψ x)*wb+x*B x)/d) =
      fun x => A x - wx*((q-ψ x)*wb+x*B x)/d := rfl
  rw [← hh]
  simpa only [zero_mul,one_mul,add_zero,id_eq,Pi.add_apply,Pi.sub_apply,Pi.neg_apply] using HI
