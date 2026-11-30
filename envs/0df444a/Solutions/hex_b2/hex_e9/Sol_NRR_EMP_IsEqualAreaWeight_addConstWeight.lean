-- Prove2me | solution 1 for NRR.EMP.IsEqualAreaWeight_addConstWeight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:39:37.204768+00:00
-- url     : https://prove2.me/submissions/537d94d6-575b-4252-b4af-3d8fc62b050b

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_6d.hex_47.Def_NRR_PowerDiagram
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_ea.hex_ea.Def_NRR_EMP_WeightShift
import Theorems.hex_95.hex_05.Thm_NRR_EMP_areaVec_addConstWeight

set_option autoImplicit true
open NRR NRR.Geometry NRR.PowerDiagram
open NRR
variable {n : ℕ}
open NRR.EMP
namespace NRR.EMP
theorem _root_.solution
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ) (c : ℝ)
    (hw : EMP.IsEqualAreaWeight K s w) :
    EMP.IsEqualAreaWeight K s (EMP.addConstWeight w c) := by
  intro i
  have := congrFun (areaVec_addConstWeight K s w c) i
  rw [IsEqualAreaWeight] at hw
  rw [this]
  exact hw i
end NRR.EMP
