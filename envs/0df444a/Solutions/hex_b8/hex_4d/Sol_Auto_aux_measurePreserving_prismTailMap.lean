-- Prove2me | solution 1 for Auto.aux_measurePreserving_prismTailMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:18:06.642564+00:00
-- url     : https://prove2.me/submissions/a9c09e92-2b94-4102-a4d5-050ff37bb196

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_ec.hex_3a.Thm_Auto_aux_measurePreserving_prismTailScalarAffine
public import Theorems.hex_70.hex_18.Thm_Auto_aux_prismTailSplitEquiv_apply
public import Theorems.hex_0a.hex_30.Thm_Auto_aux_measurePreserving_prismTailSplit
public import Theorems.hex_ff.hex_a8.Thm_Auto_aux_coordinateSum_eraseVector
public import Theorems.hex_49.hex_c5.Thm_Auto_aux_prismTailMap_zero
public import Theorems.hex_bc.hex_bc.Thm_Auto_aux_prismTailMap_succ

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k d : ℕ) (i : Fin (d + 1))
    (s : ℝ) (a : RealVector k) :
    MeasurePreserving (aux_prismTailMap i s a) volume volume := by
  refine Fin.cases ?_ (fun j => ?_) i
  · have hmap : aux_prismTailMap (0 : Fin (d + 1)) s a = id := by
      funext t
      exact aux_prismTailMap_zero s a t
    rw [hmap]
    exact MeasurePreserving.id (volume : Measure (RealVector d))
  · cases d with
    | zero => exact Fin.elim0 j
    | succ d =>
      let e₀ := aux_prismTailSplitEquiv d (0 : Fin (d + 1))
      let eⱼ := aux_prismTailSplitEquiv d j
      let A : ℝ × RealVector d → ℝ × RealVector d := fun p =>
        (s - coordinateSum a - coordinateSum p.2 - p.1, p.2)
      have he₀ : MeasurePreserving e₀ volume volume := by
        simpa [e₀] using
          (aux_measurePreserving_prismTailSplit d (0 : Fin (d + 1)))
      have heⱼ : MeasurePreserving eⱼ volume volume := by
        simpa [eⱼ] using aux_measurePreserving_prismTailSplit d j
      have hA : MeasurePreserving A volume volume := by
        simpa [A] using aux_measurePreserving_prismTailScalarAffine k d s a
      have he₀symm : MeasurePreserving e₀.symm volume volume := he₀.symm e₀
      rw [show aux_prismTailMap (Fin.succ j) s a =
          fun t : RealVector (d + 1) =>
            Fin.cons (s - coordinateSum a - coordinateSum t) (eraseVector j t) by
        funext t
        exact aux_prismTailMap_succ j s a t]
      convert he₀symm.comp (hA.comp heⱼ) using 1
      funext t
      apply e₀.injective
      change e₀ (Fin.cons (s - coordinateSum a - coordinateSum t) (eraseVector j t)) =
        e₀ (e₀.symm (A (eⱼ t)))
      rw [MeasurableEquiv.apply_symm_apply]
      rw [aux_prismTailSplitEquiv_apply]
      rw [aux_prismTailSplitEquiv_apply]
      simp only [Fin.cons_zero]
      rw [aux_coordinateSum_eraseVector d j t]
      apply Prod.ext
      · ring
      · rfl
end Auto
