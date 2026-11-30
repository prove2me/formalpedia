-- Prove2me | solution 1 for Auto.aux_measurePreserving_lastFibreEquiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:42:16.973873+00:00
-- url     : https://prove2.me/submissions/55579c23-6e12-4ef9-b5d4-1140d908a29a

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_b0.hex_eb.Thm_Auto_aux_continuous_coordinateSum
public import Theorems.hex_42.hex_33.Thm_Auto_aux_measurePreserving_lastCoordinateSplit
public import Theorems.hex_c9.hex_29.Thm_Auto_aux_volume_preserving_prod_swap


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (d : ℕ) (s : ℝ) :
    MeasurePreserving (aux_lastFibreEquiv d s)
      (volume : Measure (RealVector (d + 1)))
      ((volume : Measure ℝ).prod (volume : Measure (RealVector d))) := by
  have hsplit : MeasurePreserving (aux_lastCoordinateSplit d) volume volume :=
    aux_measurePreserving_lastCoordinateSplit d
  have hshear : MeasurePreserving
      (fun rt : RealVector d × ℝ => (rt.1, s - coordinateSum rt.1 - rt.2))
      ((volume : Measure (RealVector d)).prod (volume : Measure ℝ))
      ((volume : Measure (RealVector d)).prod (volume : Measure ℝ)) := by
    refine MeasurePreserving.skew_product
      (μa := (volume : Measure (RealVector d))) (μb := (volume : Measure (RealVector d)))
      (μc := (volume : Measure ℝ)) (μd := (volume : Measure ℝ))
      (f := id) (g := fun r t => s - coordinateSum r - t)
      (MeasurePreserving.id (volume : Measure (RealVector d))) ?_ ?_
    · exact
        ((continuous_const.sub ((aux_continuous_coordinateSum d).comp continuous_fst)).sub
          continuous_snd).measurable
    · filter_upwards [] with r
      have hneg : MeasurePreserving (fun t : ℝ => -t) volume volume :=
        Measure.measurePreserving_neg (volume : Measure ℝ)
      have hadd : MeasurePreserving (fun t : ℝ => (s - coordinateSum r) + t)
          volume volume :=
        measurePreserving_add_left (volume : Measure ℝ) (s - coordinateSum r)
      have hreflect : MeasurePreserving (fun t : ℝ => s - coordinateSum r - t)
          volume volume := by
        convert hadd.comp hneg using 1
        funext t
        simp only [Function.comp_apply]
        ring
      exact hreflect.map_eq
  have hswap : MeasurePreserving (Prod.swap : RealVector d × ℝ → ℝ × RealVector d)
      ((volume : Measure (RealVector d)).prod (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure (RealVector d))) :=
    aux_volume_preserving_prod_swap (volume : Measure (RealVector d)) (volume : Measure ℝ)
  have htotal := hswap.comp (hshear.comp hsplit)
  convert htotal using 1
  funext p
  apply Prod.ext
  · change s - coordinateSum p =
      s - coordinateSum (fun j : Fin d => p j.castSucc) - p (Fin.last d)
    unfold coordinateSum
    rw [Fin.sum_univ_castSucc]
    ring
  · rfl
end Auto
