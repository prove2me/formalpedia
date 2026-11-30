-- Prove2me | solution 1 for Kyprianou.Ch05.bivariateProjectionLaplaceAnchorV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T08:57:56.422423+00:00
-- url     : https://prove2.me/submissions/419d8e45-7868-4796-bd1b-4f4bec89790a

import Definitions.hex_de.hex_e2.Def_Kyprianou_Ch05_BivariateKilledSubordinator
import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Theorems.hex_8e.hex_cf.Thm_Kyprianou_Ch05_weightedPositivePushforwardIntegralV1
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
open MeasureTheory ProbabilityTheory Filter Set Complex Topology
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : NNReal → Ω → ℝ) (death : Ω → WithTop NNReal)
    (η dX dY : ℝ) (Pi : Measure (ℝ × ℝ))
    (h : Kyprianou.Ch05.IsKilledBivariateSubordinator P X Y death η dX dY Pi)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (t : NNReal) (r : ℝ) (hr : 0 < r) :
    let q := fun z : ℝ × ℝ => a*z.1+b*z.2
    (∫ y, Complex.exp (-(r : ℂ) * (y : ℂ)) ∂(P.map (fun w => q (X t w,Y t w)))) =
      Complex.exp (-((t : ℝ) : ℂ) * (((dX*a+dY*b : ℝ) : ℂ) * (r : ℂ) +
        ∫ z, (1 - Complex.exp (-(r : ℂ) * (q z : ℂ))) ∂Pi)) := by
  dsimp only
  have hX := Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P X h.1.1 t
  have hY := Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P Y h.2.1.1 t
  have hm : AEMeasurable (fun w => a*X t w+b*Y t w) P := (hX.const_mul a).add (hY.const_mul b)
  have hl := h.2.2.2.2.2.2.2.2.2.2.2 t (r*a) (r*b) (mul_nonneg hr.le ha) (mul_nonneg hr.le hb)
  rw [integral_map hm (by fun_prop)]
  have he1 : (fun w => Complex.exp (-(r : ℂ) * ((a*X t w+b*Y t w : ℝ) : ℂ))) =
      fun w => ((Real.exp (-(r*a)*X t w-(r*b)*Y t w) : ℝ) : ℂ) := by
    funext w
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  have he2 : (fun z : ℝ × ℝ => 1 - Complex.exp (-(r : ℂ) * ((a*z.1+b*z.2 : ℝ) : ℂ))) =
      fun z => ((1 - Real.exp (-(r*a)*z.1-(r*b)*z.2) : ℝ) : ℂ) := by
    funext z
    push_cast
    congr 2
    ring
  rw [he1,integral_complex_ofReal,hl,he2,integral_complex_ofReal,Complex.ofReal_exp]
  congr 1
  push_cast
  ring
