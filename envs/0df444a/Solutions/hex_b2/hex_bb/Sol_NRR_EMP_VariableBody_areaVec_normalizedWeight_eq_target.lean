-- Prove2me | solution 1 for NRR.EMP.VariableBody.areaVec_normalizedWeight_eq_target
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:41:51.086543+00:00
-- url     : https://prove2.me/submissions/8e872d4b-8fb0-4763-a76c-ebfdeca2162b

import Mathlib
import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Definitions.hex_fb.hex_f3.Def_NRR_EMP_VariableBody_AreaVector
import Definitions.hex_cd.hex_c9.Def_NRR_EMP_VariableBody_EqualAreaRelation
import Definitions.hex_15.hex_8a.Def_NRR_EMP_VariableBody_WeightBounds
import Definitions.hex_1a.hex_69.Def_NRR_EMP_VariableBody_WeightBox
import Definitions.hex_24.hex_85.Def_NRR_EMP_VariableBody_ClosedGraph
import Definitions.hex_d2.hex_9e.Def_NRR_EMP_VariableBody_NormalizedWeightContinuity
import Theorems.hex_4e.hex_d4.Thm_NRR_EMP_VariableBody_isEqualAreaWeight_iff_areaVec
import Theorems.hex_a6.hex_be.Thm_NRR_EMP_VariableBody_normalizedWeight_isEqualArea
import Theorems.hex_4f.hex_ca.Thm_NRR_EMP_normalizedWeight_isEqualArea
import Theorems.hex_ef.hex_c8.Thm_SphereOddDegree_RP_funext


set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
omit [CompactSpace X]
namespace NRR.EMP.VariableBody
theorem _root_.solution
    (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n)
    (z : BodySpace K A × X) :
    areaVec hA z.1 (sites z.2)
      (normalizedWeight hA hn z.1 (sites z.2)) =
        fun _ => targetArea z.1 n := by
  funext i
  exact (isEqualAreaWeight_iff_areaVec hA z.1 (sites z.2)
    (normalizedWeight hA hn z.1 (sites z.2))).mp
    (normalizedWeight_isEqualArea hA hn z.1 (sites z.2)) i
end NRR.EMP.VariableBody
