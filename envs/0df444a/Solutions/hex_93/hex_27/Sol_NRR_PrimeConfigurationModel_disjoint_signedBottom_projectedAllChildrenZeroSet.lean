-- Prove2me | solution 1 for NRR.PrimeConfigurationModel.disjoint_signedBottom_projectedAllChildrenZeroSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:43:54.915386+00:00
-- url     : https://prove2.me/submissions/1881e2bf-fd9c-437f-8816-a1cbf16a8643

import Definitions.hex_a0.hex_52.Def_NRR_PrimeRefinement_SeparatorCertificate
import Definitions.hex_c5.hex_8b.Def_NRR_Multivalued_Separator_Complement
import Definitions.hex_3d.hex_07.Def_NRR_PrimeRefinement_ProjectedZeroSet
import Theorems.hex_37.hex_f4.Thm_NRR_PrimeConfigurationModel_not_mem_projectedAllChildrenZeroSet_left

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
    Disjoint (signedBottom (BodySpace K A))
      (M.projectedAllChildrenZeroSet hA φ) := by
  rw [Set.disjoint_left]
  rintro ⟨C, y⟩ hy hzero
  change y = SignedInterval.left at hy
  subst y
  exact M.not_mem_projectedAllChildrenZeroSet_left hA φ C hzero
end NRR.PrimeConfigurationModel
