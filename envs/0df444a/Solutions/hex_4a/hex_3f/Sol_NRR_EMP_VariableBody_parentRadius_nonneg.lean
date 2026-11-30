-- Prove2me | solution 1 for NRR.EMP.VariableBody.parentRadius_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:48:01.431239+00:00
-- url     : https://prove2.me/submissions/0bb1c7b6-071c-4a8d-8600-38c70e140c16

import Mathlib
import Definitions.hex_22.hex_e9.Def_NRR_EMP_VariableBody_Phase1Interface
import Definitions.hex_92.hex_ef.Def_NRR_EMP_VariableBody_CompactSiteFamily

set_option autoImplicit true
open NRR NRR.Geometry
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
namespace NRR.EMP.VariableBody
theorem _root_.solution (K : Geometry.ConvexBody Plane) : 0 ≤ parentRadius K :=
  (exists_parentRadius K).choose_spec.1
end NRR.EMP.VariableBody
