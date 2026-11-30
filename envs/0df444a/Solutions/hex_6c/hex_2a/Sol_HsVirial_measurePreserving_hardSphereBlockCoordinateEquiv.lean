-- Prove2me | solution 1 for HsVirial.measurePreserving_hardSphereBlockCoordinateEquiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:28:30.515452+00:00
-- url     : https://prove2.me/submissions/872b1aec-95bb-4d75-a169-037e5980f45f

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Theorems.hex_79.hex_e4.Thm_HsVirial_measurePreserving_curry_pi


set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution (m q : Nat) :
    MeasurePreserving (hardSphereBlockCoordinateEquiv m q)
      (volume : Measure (Fin (m * 2 + q) → HSPosition 3))
      (volume : Measure ((Fin m → (HSPosition 3 × HSPosition 3)) ×
        (Fin q → HSPosition 3))) := by
  let eReindex : (Fin (m * 2 + q) → HSPosition 3) ≃ᵐ
      ((Fin (m * 2) ⊕ Fin q) → HSPosition 3) :=
    (MeasurableEquiv.piCongrLeft
      (fun _ : Fin (m * 2 + q) => HSPosition 3)
      (@finSumFinEquiv (m * 2) q)).symm
  let eSplit : ((Fin (m * 2) ⊕ Fin q) → HSPosition 3) ≃ᵐ
      ((Fin (m * 2) → HSPosition 3) × (Fin q → HSPosition 3)) :=
    MeasurableEquiv.sumPiEquivProdPi
      (fun _ : Fin (m * 2) ⊕ Fin q => HSPosition 3)
  let eGroup : (Fin (m * 2) → HSPosition 3) ≃ᵐ
      (Fin m × Fin 2 → HSPosition 3) :=
    (MeasurableEquiv.piCongrLeft
      (fun _ : Fin (m * 2) => HSPosition 3)
      (@finProdFinEquiv m 2)).symm
  let ePair : (Fin m × Fin 2 → HSPosition 3) ≃ᵐ
      (Fin m → (HSPosition 3 × HSPosition 3)) :=
    (MeasurableEquiv.curry (Fin m) (Fin 2) (HSPosition 3)).trans
      (MeasurableEquiv.piCongrRight
        (fun _ : Fin m => MeasurableEquiv.finTwoArrow))
  have hReindex : MeasurePreserving eReindex := by
    exact MeasurePreserving.symm
      (MeasurableEquiv.piCongrLeft
        (fun _ : Fin (m * 2 + q) => HSPosition 3)
        (@finSumFinEquiv (m * 2) q))
      (volume_measurePreserving_piCongrLeft
        (fun _ : Fin (m * 2 + q) => HSPosition 3)
        (@finSumFinEquiv (m * 2) q))
  have hSplit : MeasurePreserving eSplit :=
    volume_measurePreserving_sumPiEquivProdPi _
  have hGroup : MeasurePreserving eGroup := by
    exact MeasurePreserving.symm
      (MeasurableEquiv.piCongrLeft
        (fun _ : Fin (m * 2) => HSPosition 3)
        (@finProdFinEquiv m 2))
      (volume_measurePreserving_piCongrLeft
        (fun _ : Fin (m * 2) => HSPosition 3)
        (@finProdFinEquiv m 2))
  have hPair : MeasurePreserving ePair := by
    have hCurry : MeasurePreserving
        (MeasurableEquiv.curry (Fin m) (Fin 2) (HSPosition 3)) volume volume := by
      exact MeasurePreserving.symm
        (MeasurableEquiv.curry (Fin m) (Fin 2) (HSPosition 3)).symm
        (measurePreserving_curry_pi (μ := (volume : Measure (HSPosition 3))))
    have hPi : MeasurePreserving
        (MeasurableEquiv.piCongrRight
          (fun _ : Fin m =>
            MeasurableEquiv.finTwoArrow (α := HSPosition 3))) volume volume := by
      change MeasurePreserving
        (fun (x : Fin m → (Fin 2 → HSPosition 3)) (i : Fin m) =>
          MeasurableEquiv.finTwoArrow (x i)) volume volume
      exact volume_preserving_pi (fun _ =>
        volume_preserving_finTwoArrow (HSPosition 3))
    exact hCurry.trans hPi
  have hProd : MeasurePreserving
      (MeasurableEquiv.prodCongr (eGroup.trans ePair)
        (MeasurableEquiv.refl (Fin q → HSPosition 3))) := by
    exact (hGroup.trans hPair).prod (MeasurePreserving.id volume)
  change MeasurePreserving
    (eReindex.trans (eSplit.trans
      (MeasurableEquiv.prodCongr (eGroup.trans ePair)
        (MeasurableEquiv.refl (Fin q → HSPosition 3))))) volume volume
  exact hReindex.trans (hSplit.trans hProd)
end HsVirial
