-- Prove2me | solution 1 for NRR.NiceMV.continuous_childEvalVec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:56:55.267144+00:00
-- url     : https://prove2.me/submissions/857783cc-6971-4e38-bf41-22d65ad7df68

import Definitions.hex_f0.hex_fc.Def_NRR_Multivalued_Operations
import Definitions.hex_1f.hex_92.Def_NRR_Multivalued_PhaseInterfaces
import Definitions.hex_89.hex_93.Def_NRR_Multivalued_ChildEvaluation
import Theorems.hex_2d.hex_aa.Thm_NRR_NiceMV_continuous_childEval

set_option autoImplicit true
open NRR.Geometry
open NRR
open NRR.NiceMV
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}
variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable (sites : EMP.VariableBody.SiteFamily X n)
variable (hA : 0 < A) (hn : 0 < n)
variable (φ : NiceMV (BodySpace K (A / (n : ℝ))))
namespace NRR.NiceMV
theorem _root_.solution :
    Continuous fun z : (BodySpace K A × X) × SignedInterval =>
      fun i : Fin n => φ.childEval sites hA hn z i :=
  continuous_pi (fun i => φ.continuous_childEval sites hA hn i)
end NRR.NiceMV
