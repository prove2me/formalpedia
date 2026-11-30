-- Prove2me | solution 1 for NRR.EMP.VariableBody.continuous_normalizedWeightBox
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:43:49.364987+00:00
-- url     : https://prove2.me/submissions/891f613f-c0c9-4f04-8328-916cb7a041ae

import Mathlib
import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Definitions.hex_fb.hex_f3.Def_NRR_EMP_VariableBody_AreaVector
import Definitions.hex_cd.hex_c9.Def_NRR_EMP_VariableBody_EqualAreaRelation
import Definitions.hex_15.hex_8a.Def_NRR_EMP_VariableBody_WeightBounds
import Definitions.hex_1a.hex_69.Def_NRR_EMP_VariableBody_WeightBox
import Definitions.hex_24.hex_85.Def_NRR_EMP_VariableBody_ClosedGraph
import Definitions.hex_d2.hex_9e.Def_NRR_EMP_VariableBody_NormalizedWeightContinuity
import Theorems.hex_73.hex_7b.Thm_NRR_EMP_VariableBody_isClosed_graph_normalizedWeightBox
import Theorems.hex_36.hex_77.Thm_NRR_EMP_VariableBody_continuous_of_isClosed_graph_of_compact


set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
namespace NRR.EMP.VariableBody
theorem _root_.solution
    (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n) :
    Continuous (normalizedWeightBox (K := K) sites hA hn) :=
  continuous_of_isClosed_graph_of_compact
    (normalizedWeightBox (K := K) sites hA hn)
    (isClosed_graph_normalizedWeightBox sites hA hn)
end NRR.EMP.VariableBody
