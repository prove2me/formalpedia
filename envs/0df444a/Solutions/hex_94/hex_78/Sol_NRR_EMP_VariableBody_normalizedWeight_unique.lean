-- Prove2me | solution 1 for NRR.EMP.VariableBody.normalizedWeight_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:33:40.480952+00:00
-- url     : https://prove2.me/submissions/b520fd4a-6cfe-40bf-a666-fca1940672a2

import Definitions.hex_22.hex_e9.Def_NRR_EMP_VariableBody_Phase1Interface
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
import Definitions.hex_5b.hex_c0.Def_NRR_EMP_NormalizedWeightSelection
import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Theorems.hex_d2.hex_5d.Thm_NRR_EMP_normalizedWeight_unique


set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR NRR.EMP NRR.EMP.VariableBody
namespace NRR.EMP.VariableBody
theorem _root_.solution
    {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}
    (hA : 0 < A) (hn : 0 < n)
    (C : BodySpace K A) (s : Config n)
    {w : Fin n → ℝ}
    (hw : IsNormalizedEqualAreaWeight hA C s w) :
    w = normalizedWeight hA hn C s :=
  EMP.normalizedWeight_unique (solidBody hA C) s.pts hn s.injective_pts hw.1 hw.2
end NRR.EMP.VariableBody
