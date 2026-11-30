-- Prove2me | solution 1 for Auto.aux_aToLambda.globalChange_measurePreserving
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:13:39.955547+00:00
-- url     : https://prove2.me/submissions/a33d5112-41b4-4cfd-963e-d8f0ee7ce9a7

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Theorems.hex_27.hex_4d.Thm_Auto_aux_aToLambda_coordinateSum_neg
public import Theorems.hex_b0.hex_eb.Thm_Auto_aux_continuous_coordinateSum


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
open Auto.aux_aToLambda
variable {n : ℕ}
namespace Auto.aux_aToLambda
theorem _root_.solution (d : ℕ) :
    MeasurePreserving (globalChange d) volume volume := by
  let A := RealVector (d + 1)
  have hneg : MeasurePreserving (fun x : A => -x) volume volume :=
    Measure.measurePreserving_neg volume
  have hnegProd : MeasurePreserving
      (fun q : A × (ℝ × ℝ) => (-q.1, q.2)) volume volume := by
    change MeasurePreserving
      (Prod.map (fun x : A => -x) (id : ℝ × ℝ → ℝ × ℝ)) volume volume
    simpa only [Measure.volume_eq_prod, id_eq] using
      hneg.prod (MeasurePreserving.id (volume : Measure (ℝ × ℝ)))
  have hshearProd : MeasurePreserving
      (fun q : A × (ℝ × ℝ) =>
        (q.1, (q.2.1 - coordinateSum q.1, q.2.2 - coordinateSum q.1)))
      ((volume : Measure A).prod (volume : Measure (ℝ × ℝ)))
      ((volume : Measure A).prod (volume : Measure (ℝ × ℝ))) := by
    refine MeasurePreserving.skew_product
      (μa := (volume : Measure A)) (μb := (volume : Measure A))
      (μc := (volume : Measure (ℝ × ℝ))) (μd := (volume : Measure (ℝ × ℝ)))
      (f := id) (g := fun x y =>
        (y.1 - coordinateSum x, y.2 - coordinateSum x))
      (MeasurePreserving.id (volume : Measure A)) ?_ ?_
    · exact
        (((continuous_fst.comp continuous_snd).sub
          ((aux_continuous_coordinateSum (d + 1)).comp continuous_fst)).prodMk
          ((continuous_snd.comp continuous_snd).sub
            ((aux_continuous_coordinateSum (d + 1)).comp continuous_fst))).measurable
    · filter_upwards [] with x
      have htranslate : MeasurePreserving
          (fun r : ℝ => r - coordinateSum x) volume volume := by
        simpa [sub_eq_add_neg] using
          (measurePreserving_add_right (volume : Measure ℝ) (-coordinateSum x))
      have hpair : MeasurePreserving
          (fun y : ℝ × ℝ =>
            (y.1 - coordinateSum x, y.2 - coordinateSum x)) volume volume := by
        change MeasurePreserving
          (Prod.map (fun r : ℝ => r - coordinateSum x)
            (fun r : ℝ => r - coordinateSum x)) volume volume
        simpa only [Measure.volume_eq_prod] using htranslate.prod htranslate
      exact hpair.map_eq
  have hshear : MeasurePreserving
      (fun q : A × (ℝ × ℝ) =>
        (q.1, (q.2.1 - coordinateSum q.1, q.2.2 - coordinateSum q.1)))
      volume volume := by
    simpa only [Measure.volume_eq_prod] using hshearProd
  have htotal := hshear.comp hnegProd
  convert htotal using 1
  funext q
  rcases q with ⟨x, r, s⟩
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · change r + coordinateSum x = r - coordinateSum (-x)
      rw [coordinateSum_neg]
      ring
    · change s + coordinateSum x = s - coordinateSum (-x)
      rw [coordinateSum_neg]
      ring
end Auto.aux_aToLambda
