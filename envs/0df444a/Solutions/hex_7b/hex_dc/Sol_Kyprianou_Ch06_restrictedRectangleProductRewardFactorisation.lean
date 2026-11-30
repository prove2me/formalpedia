-- Prove2me | solution 1 for Kyprianou.Ch06.restrictedRectangleProductRewardFactorisation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:18:28.316202+00:00
-- url     : https://prove2.me/submissions/80c78a49-6910-4678-a610-6ffbc13af2e3

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic
open MeasureTheory Set Filter
set_option autoImplicit false

/-- Rectangle factorisation of restricted laws gives factorisation of product rewards. -/
theorem solution {Omega A B : Type} [MeasurableSpace Omega]
    [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure Omega) [IsFiniteMeasure P]
    (Y : Omega → A) (Z I : Omega → B)
    (hY : Measurable Y) (hZ : Measurable Z) (hI : Measurable I)
    (S U V : Set Omega)
    (hrect : ∀ (C : Set A) (D : Set B), MeasurableSet C → MeasurableSet D →
      P (S ∩ (Y ⁻¹' C ∩ Z ⁻¹' D)) = P (U ∩ Y ⁻¹' C) * P (V ∩ I ⁻¹' D))
    (f : A → ℝ) (g : B → ℝ) (hf : Measurable f) (hg : Measurable g) :
    (∫ w in S, f (Y w) * g (Z w) ∂P) =
      (∫ w in U, f (Y w) ∂P) * ∫ w in V, g (I w) ∂P := by
  let m := Measure.map Y (P.restrict U)
  let n := Measure.map I (P.restrict V)
  let K : Omega → A × B := fun w => (Y w,Z w)
  have hK : Measurable K := hY.prodMk hZ
  have hm : IsFiniteMeasure m := Measure.isFiniteMeasure_map (P.restrict U) Y
  have hn : IsFiniteMeasure n := Measure.isFiniteMeasure_map (P.restrict V) I
  have hJ : Measure.map K (P.restrict S) = m.prod n := by
    symm
    apply Measure.prod_eq
    intro C D hC hD
    dsimp only [m,n]
    rw [Measure.map_apply hK (hC.prod hD),Measure.map_apply hY hC,Measure.map_apply hI hD,
      Measure.restrict_apply (hK (hC.prod hD)),Measure.restrict_apply (hY hC),
      Measure.restrict_apply (hI hD)]
    have he : K ⁻¹' (C ×ˢ D) = Y ⁻¹' C ∩ Z ⁻¹' D := by
      ext w
      rfl
    rw [he,inter_comm (Y ⁻¹' C ∩ Z ⁻¹' D) S,inter_comm (Y ⁻¹' C) U,inter_comm (I ⁻¹' D) V]
    exact hrect C D hC hD
  have hG : Measurable (fun z : A × B => f z.1 * g z.2) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  calc
    (∫ w in S, f (Y w) * g (Z w) ∂P) =
        ∫ z : A × B, f z.1 * g z.2 ∂Measure.map K (P.restrict S) :=
      (integral_map hK.aemeasurable hG.aestronglyMeasurable).symm
    _ = ∫ z : A × B, f z.1 * g z.2 ∂m.prod n := by rw [hJ]
    _ = (∫ a, f a ∂m) * ∫ b, g b ∂n := integral_prod_mul f g
    _ = _ := by
      dsimp only [m,n]
      rw [integral_map hY.aemeasurable hf.aestronglyMeasurable,
        integral_map hI.aemeasurable hg.aestronglyMeasurable]
