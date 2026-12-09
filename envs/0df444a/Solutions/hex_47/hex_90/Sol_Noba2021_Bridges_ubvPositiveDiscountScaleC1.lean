-- Prove2me | solution 1 for Noba2021.Bridges.ubvPositiveDiscountScaleC1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:26:05.407114+00:00
-- url     : https://prove2.me/submissions/7194ef4a-8731-4bd6-aab5-3548c736c41d

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_49.hex_ac.Thm_AvramDividend_Classical_unbounded_esscher_excursion_integrated_scale_representation
import Theorems.hex_5f.hex_27.Thm_AvramDividend_Classical_tilted_scale_contDiffOn_of_integrated_tail_representation
import Mathlib
open scoped NNReal
open MeasureTheory ProbabilityTheory Set AvramDividend.Classical
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} [IsProbabilityMeasure P]
    (X : SpectrallyNegativeLevy P F) (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W) (hnbv : ¬ X.BoundedVariation) :
    ContDiffOn ℝ 1 W (Ioi (0 : ℝ)) := by
  obtain ⟨φ,μ,_,_,_,hc,h⟩ :=
    unbounded_esscher_excursion_integrated_scale_representation X q hq W hW hnbv
  let V (x : ℝ) := Real.exp (-(φ*x))*W x
  have hV : ContDiffOn ℝ 1 V (Ioi (0 : ℝ)) :=
    tilted_scale_contDiffOn_of_integrated_tail_representation W φ μ hc h V (fun _ _ => rfl)
  have he : ContDiffOn ℝ 1 (fun x : ℝ => Real.exp (φ*x)) (Ioi (0 : ℝ)) := by fun_prop
  refine (he.mul hV).congr (fun x _ => ?_)
  dsimp only [V]
  rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
