-- Prove2me | solution 1 for NRR.PrimeConfigurationModel.isClosed_allChildrenZeroSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:27:14.826015+00:00
-- url     : https://prove2.me/submissions/2e32da32-116a-4c08-93eb-098411b971e0

import Definitions.hex_a2.hex_02.Def_NRR_PrimeModel_ChildEquivariance
import Definitions.hex_a1.hex_1c.Def_NRR_PrimeModel_ChildTestMap
import Theorems.hex_46.hex_6d.Thm_NRR_PrimeConfigurationModel_continuous_childTestMap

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
    IsClosed (M.allChildrenZeroSet hA φ) :=
  isClosed_eq (M.continuous_childTestMap hA φ) continuous_const
end NRR.PrimeConfigurationModel
