-- Prove2me | solution 1 for NRR.PrimeConfigurationModel.allChildrenZeroSet_disjoint_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:41:37.605706+00:00
-- url     : https://prove2.me/submissions/9242fb40-a259-4019-bedf-bf3672a21260

import Definitions.hex_a1.hex_1c.Def_NRR_PrimeModel_ChildTestMap
import Definitions.hex_09.hex_04.Def_NRR_PrimeModel_BoundaryOrthants
import Theorems.hex_60.hex_86.Thm_NRR_zero_not_mem_positiveOrthant
import Theorems.hex_8b.hex_79.Thm_NRR_PrimeConfigurationModel_childTestMap_right_mem_positive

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
    (φ : NiceMV (BodySpace K (A / (p : ℝ)))) :
    Disjoint (M.allChildrenZeroSet hA φ) (M.rightBoundary K A) := by
  rw [Set.disjoint_left]
  rintro ⟨⟨C, x⟩, t⟩ hz hright
  change t = SignedInterval.right at hright
  subst t
  have hzero : M.childTestMap hA φ ((C, x), SignedInterval.right) = 0 := hz
  have hpos := M.childTestMap_right_mem_positive hA φ C x
  exact zero_not_mem_positiveOrthant hp (hzero ▸ hpos)
end NRR.PrimeConfigurationModel
