-- Prove2me | solution 1 for Kyprianou.Ch07.regularlyVaryingAtInfinity_of_tendsto_ratio_one
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-30T12:57:22.403666+00:00
-- url     : https://prove2.me/submissions/6619fe9a-2b97-479b-9b23-2b4ca735cc29

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution
    {F G : Real → Real} {rho : Real}
    (hF : ∀ x : Real, 0 < x → 0 < F x)
    (hG : ∀ x : Real, 0 < x → 0 < G x)
    (hRatio : Tendsto (fun x : Real => F x / G x) atTop (nhds (1 : Real)))
    (hRegular : Kyprianou.Ch05.RegularlyVaryingAtInfinity G rho) :
    Kyprianou.Ch05.RegularlyVaryingAtInfinity F rho := by
  obtain ⟨-, hGreg⟩ := hRegular
  refine ⟨hF, fun lambda hlambda => ?_⟩
  have hscale : Tendsto (fun x : Real => lambda * x) atTop atTop := by
    simpa using tendsto_id.const_mul_atTop hlambda
  have h1 : Tendsto (fun x : Real => F (lambda * x) / G (lambda * x)) atTop
      (nhds (1 : Real)) :=
    hRatio.comp hscale
  have h2 : Tendsto (fun x : Real => G (lambda * x) / G x) atTop
      (nhds (lambda ^ rho)) :=
    hGreg lambda hlambda
  have h3 : Tendsto (fun x : Real => G x / F x) atTop (nhds (1 : Real)) := by
    have h := hRatio.inv₀ (show (1 : Real) ≠ 0 by norm_num)
    rw [inv_one] at h
    exact h.congr (fun x => inv_div (F x) (G x))
  have hprod := h1.mul (h2.mul h3)
  simp only [mul_one, one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : Real)] with x hx
  have hx0 : (0 : Real) < x := lt_of_lt_of_le one_pos hx
  have hGx : G x ≠ 0 := ne_of_gt (hG x hx0)
  have hGlx : G (lambda * x) ≠ 0 := ne_of_gt (hG _ (mul_pos hlambda hx0))
  have hFx : F x ≠ 0 := ne_of_gt (hF x hx0)
  field_simp
