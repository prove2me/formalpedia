-- Prove2me | solution 1 for HsVirial.measurePreserving_hardSphereParentDifferenceLinearMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:42:06.396292+00:00
-- url     : https://prove2.me/submissions/a9557177-a5b7-4e5d-a2a4-ad5e7cf99085

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Theorems.hex_78.hex_07.Thm_HsVirial_hardSphereParentDifferenceLinearMap_det

set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (parent : ι → Option ι) (ord : LinearOrder ι)
    (hlt : ∀ i p, parent i = some p → @LT.lt ι ord.toLT p i) :
    MeasurePreserving (hardSphereParentDifferenceLinearMap parent)
      (volume : Measure (ι → ℝ)) (volume : Measure (ι → ℝ)) := by
  have hdet : LinearMap.det (hardSphereParentDifferenceLinearMap parent) ≠ 0 := by
    rw [hardSphereParentDifferenceLinearMap_det parent ord hlt]
    norm_num
  have hmatrix := Real.map_linearMap_volume_pi_eq_smul_volume_pi hdet
  refine ⟨?_, ?_⟩
  · exact (hardSphereParentDifferenceLinearMap parent).continuous_of_finiteDimensional.measurable
  · rw [hmatrix, hardSphereParentDifferenceLinearMap_det parent ord hlt]
    norm_num
end HsVirial
