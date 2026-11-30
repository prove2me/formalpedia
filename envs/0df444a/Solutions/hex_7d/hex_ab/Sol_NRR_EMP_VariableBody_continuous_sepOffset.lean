-- Prove2me | solution 1 for NRR.EMP.VariableBody.continuous_sepOffset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:35:21.638319+00:00
-- url     : https://prove2.me/submissions/b42f2166-1ac5-40d1-93d1-10779ce4d720

import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Definitions.hex_72.hex_d0.Def_NRR_PowerDiagram_CellAreaContinuityWeights
import Definitions.hex_18.hex_53.Def_NRR_ConfigurationSpace
import Definitions.hex_53.hex_22.Def_NRR_EMP_VariableBody_HalfspaceCoefficients
import Theorems.hex_ee.hex_5a.Thm_NRR_Config_continuous_pts


set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open scoped RealInnerProductSpace
open NRR NRR.EMP NRR.EMP.VariableBody
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ} (hA : 0 < A)
namespace NRR.EMP.VariableBody
theorem _root_.solution (i j : Fin n) :
    Continuous fun z : Config n × (Fin n → ℝ) =>
      sepOffset z.1 z.2 i j := by
  unfold sepOffset PowerDiagram.sepOffset
  have hpts : Continuous fun z : Config n × (Fin n → ℝ) => z.1.pts :=
    Config.continuous_pts.comp continuous_fst
  have hj : Continuous fun z : Config n × (Fin n → ℝ) => z.1.pts j :=
    (continuous_apply j).comp hpts
  have hi : Continuous fun z : Config n × (Fin n → ℝ) => z.1.pts i :=
    (continuous_apply i).comp hpts
  have hwj : Continuous fun z : Config n × (Fin n → ℝ) => z.2 j :=
    (continuous_apply j).comp continuous_snd
  have hwi : Continuous fun z : Config n × (Fin n → ℝ) => z.2 i :=
    (continuous_apply i).comp continuous_snd
  exact (((hj.norm.pow 2).sub (hi.norm.pow 2)).sub hwj).add hwi
end NRR.EMP.VariableBody
