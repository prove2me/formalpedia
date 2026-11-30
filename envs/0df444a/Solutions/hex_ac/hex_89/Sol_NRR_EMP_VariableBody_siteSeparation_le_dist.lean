-- Prove2me | solution 1 for NRR.EMP.VariableBody.siteSeparation_le_dist
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:51:51.41013+00:00
-- url     : https://prove2.me/submissions/ffec870c-2bf4-4431-b106-cc3a65e3d0b8

import Mathlib
import Definitions.hex_22.hex_e9.Def_NRR_EMP_VariableBody_Phase1Interface
import Definitions.hex_92.hex_ef.Def_NRR_EMP_VariableBody_CompactSiteFamily

set_option autoImplicit true
open NRR NRR.Geometry
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
namespace NRR.EMP.VariableBody
theorem _root_.solution
    (sites : SiteFamily X n) (x : X) {i j : Fin n} (hij : i ≠ j) :
    siteSeparation sites ≤ dist ((sites x).pts i) ((sites x).pts j) :=
  (exists_uniformSiteSeparation sites).choose_spec.2 x i j hij
end NRR.EMP.VariableBody
