-- Prove2me | solution 1 for NRR.PrimeConfigurationModel.childTestMap_right_mem_positive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:28:42.412272+00:00
-- url     : https://prove2.me/submissions/a8e858b5-14d6-4389-af31-d2e080e76695

import Definitions.hex_a1.hex_1c.Def_NRR_PrimeModel_ChildTestMap
import Definitions.hex_09.hex_04.Def_NRR_PrimeModel_BoundaryOrthants
import Theorems.hex_4d.hex_cf.Thm_NRR_NiceMV_eval_right_pos


set_option autoImplicit true
open NRR
open Geometry
variable {p : ℕ}
variable {hp : Nat.Prime p}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
open NRR.PrimeConfigurationModel
namespace NRR.PrimeConfigurationModel
theorem _root_.solution
    (M : PrimeConfigurationModel hp)
    (hA : 0 < A)
    (φ : NiceMV (BodySpace K (A / (p : ℝ))))
    (C : BodySpace K A) (x : M.Point) :
    M.childTestMap hA φ ((C, x), SignedInterval.right) ∈ positiveOrthant p := by
  intro i
  exact φ.eval_right_pos _
end NRR.PrimeConfigurationModel
