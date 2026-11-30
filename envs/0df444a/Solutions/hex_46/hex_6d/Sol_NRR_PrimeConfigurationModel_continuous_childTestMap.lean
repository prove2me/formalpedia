-- Prove2me | solution 1 for NRR.PrimeConfigurationModel.continuous_childTestMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:15:44.959221+00:00
-- url     : https://prove2.me/submissions/f530dc02-4ce8-4eb5-bebf-c9f82658820b

import Definitions.hex_a2.hex_02.Def_NRR_PrimeModel_ChildEquivariance
import Definitions.hex_a1.hex_1c.Def_NRR_PrimeModel_ChildTestMap
import Theorems.hex_83.hex_bf.Thm_NRR_NiceMV_continuous_childEvalVec


set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ} {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
open NRR.PrimeConfigurationModel
namespace NRR.PrimeConfigurationModel
theorem _root_.solution
    (M : PrimeConfigurationModel hp)
    (hA : 0 < A)
    (φ : NiceMV (BodySpace K (A / (p : ℝ)))) :
    Continuous (M.childTestMap hA φ) :=
  φ.continuous_childEvalVec M.sites hA hp.pos
end NRR.PrimeConfigurationModel
