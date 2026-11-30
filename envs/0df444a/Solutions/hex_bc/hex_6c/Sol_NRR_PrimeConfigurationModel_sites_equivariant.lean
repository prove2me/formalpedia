-- Prove2me | solution 1 for NRR.PrimeConfigurationModel.sites_equivariant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:39:54.613318+00:00
-- url     : https://prove2.me/submissions/6a976eb8-0b70-4af7-826d-6abfef51fbbf

import Definitions.hex_0d.hex_fc.Def_NRR_PrimeModel_Model
import Definitions.hex_0e.hex_33.Def_NRR_PrimeModel_ModelSites

set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ} {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
open NRR.PrimeConfigurationModel
namespace NRR.PrimeConfigurationModel
theorem _root_.solution (M : PrimeConfigurationModel hp) :
    IsPrimeEquivariant (hp := hp) M.sites :=
  M.toConfig_equivariant
end NRR.PrimeConfigurationModel
