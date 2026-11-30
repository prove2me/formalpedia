-- Prove2me | solution 1 for NRR.PrimeConfigurationModel.allChildrenZeroSet_invariant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:40:35.996976+00:00
-- url     : https://prove2.me/submissions/c972df1f-f062-4c3d-9efd-cb013880250e

import Definitions.hex_a2.hex_02.Def_NRR_PrimeModel_ChildEquivariance
import Definitions.hex_a1.hex_1c.Def_NRR_PrimeModel_ChildTestMap
import Theorems.hex_d8.hex_71.Thm_NRR_PrimeConfigurationModel_childTestMap_smul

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
    ∀ g : PrimeSymmetry hp,
      ∀ z ∈ M.allChildrenZeroSet hA φ,
        M.smulBodyPointInterval (K := K) (A := A) g z ∈
          M.allChildrenZeroSet hA φ := by
  intro g z hz
  change M.childTestMap hA φ
    (M.smulBodyPointInterval (K := K) (A := A) g z) = 0
  rw [M.childTestMap_smul hA φ g z, hz, smul_zero]
end NRR.PrimeConfigurationModel
