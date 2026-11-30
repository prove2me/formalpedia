-- Prove2me | solution 1 for NRR.EMP.normalizedWeight_relabel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:36:22.134727+00:00
-- url     : https://prove2.me/submissions/32fc24f3-05b7-4fcc-8987-09ae552c757d

import Mathlib
import Definitions.hex_f3.hex_3c.Def_NRR_EMP_PowerPartitionPerimeter
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace
import Definitions.hex_fc.hex_20.Def_NRR_TestMap_EquivarianceCore
import Theorems.hex_a4.hex_89.Thm_NRR_PowerDiagram_cell_relabel
import Theorems.hex_2c.hex_4b.Thm_NRR_EMP_WeightNormalized_iff
import Theorems.hex_4f.hex_ca.Thm_NRR_EMP_normalizedWeight_isEqualArea
import Theorems.hex_4f.hex_53.Thm_NRR_EMP_normalizedWeight_normalized
import Theorems.hex_d2.hex_5d.Thm_NRR_EMP_normalizedWeight_unique


set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}
namespace NRR
namespace EMP
theorem _root_.solution
    (K : Geometry.ConvexBody Plane) (hn : 0 < n)
    (σ : Equiv.Perm (Fin n)) (s : Config n) :
    EMP.normalizedWeight K (Config.relabel σ s).pts hn (Config.relabel σ s).injective_pts
      = fun i => EMP.normalizedWeight K s.pts hn s.injective_pts (σ.symm i) := by
  refine' ( EMP.normalizedWeight_unique _ _ _ _ _ _ ).symm
  generalize_proofs at *;
  · intro i;
    convert EMP.normalizedWeight_isEqualArea K s.pts hn s.injective_pts ( σ.symm i ) using 1
    generalize_proofs at *;
    unfold areaVec PowerDiagram.areaVec PowerDiagram.bodyCellArea PowerDiagram.bodyCellSet
    generalize_proofs at *;
    exact PowerDiagram.cell_relabel σ s.pts _ _ ▸ rfl;
  · rw [ EMP.WeightNormalized_iff ];
    rw [ Equiv.sum_comp σ.symm ] ; exact EMP.normalizedWeight_normalized K s.pts hn s.injective_pts;
end EMP
end NRR
