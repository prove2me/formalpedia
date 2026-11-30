-- Prove2me | solution 1 for NRR.EMP.VariableBody.continuous_areaVec_normalizedWeight_compactFamily
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:43:03.886157+00:00
-- url     : https://prove2.me/submissions/76199a58-6a5b-4100-9636-db9fb17246a9

import Mathlib
import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Definitions.hex_fb.hex_f3.Def_NRR_EMP_VariableBody_AreaVector
import Definitions.hex_cd.hex_c9.Def_NRR_EMP_VariableBody_EqualAreaRelation
import Definitions.hex_15.hex_8a.Def_NRR_EMP_VariableBody_WeightBounds
import Definitions.hex_1a.hex_69.Def_NRR_EMP_VariableBody_WeightBox
import Definitions.hex_24.hex_85.Def_NRR_EMP_VariableBody_ClosedGraph
import Definitions.hex_d2.hex_9e.Def_NRR_EMP_VariableBody_NormalizedWeightContinuity
import Theorems.hex_b2.hex_bb.Thm_NRR_EMP_VariableBody_areaVec_normalizedWeight_eq_target
import Theorems.hex_ed.hex_9e.Thm_NRR_EMP_VariableBody_continuous_targetArea
import Theorems.hex_ef.hex_c8.Thm_SphereOddDegree_RP_funext


set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
omit [CompactSpace X]
namespace NRR.EMP.VariableBody
theorem _root_.solution
    (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n) :
    Continuous fun z : BodySpace K A × X =>
      areaVec hA z.1 (sites z.2)
        (normalizedWeight hA hn z.1 (sites z.2)) := by
  have hfun :
      (fun z : BodySpace K A × X =>
          areaVec hA z.1 (sites z.2) (normalizedWeight hA hn z.1 (sites z.2)))
        = fun z : BodySpace K A × X => fun _ : Fin n => targetArea z.1 n := by
    funext z
    exact areaVec_normalizedWeight_eq_target sites hA hn z
  rw [hfun]
  exact continuous_pi (fun _ => continuous_targetArea.comp continuous_fst)
end NRR.EMP.VariableBody
