-- Prove2me | solution 1 for NRR.PrimeConfigurationModel.not_mem_projectedAllChildrenZeroSet_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:20:32.647608+00:00
-- url     : https://prove2.me/submissions/db3d5174-2e11-4b90-a06f-f97f4d5251ad

import Definitions.hex_a0.hex_52.Def_NRR_PrimeRefinement_SeparatorCertificate
import Definitions.hex_c5.hex_8b.Def_NRR_Multivalued_Separator_Complement
import Definitions.hex_3d.hex_07.Def_NRR_PrimeRefinement_ProjectedZeroSet
import Theorems.hex_d1.hex_25.Thm_NRR_PrimeConfigurationModel_mem_projectedAllChildrenZeroSet_iff
import Theorems.hex_ed.hex_19.Thm_NRR_NiceMV_not_zero_right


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
    (φ : NiceMV (BodySpace K (A / (p : ℝ))))
    (C : BodySpace K A) :
    (C, SignedInterval.right) ∉ M.projectedAllChildrenZeroSet hA φ := by
  intro hz
  obtain ⟨x, hx⟩ :=
    (M.mem_projectedAllChildrenZeroSet_iff hA φ
      (C, SignedInterval.right)).mp hz
  let i : Fin p := ⟨0, hp.pos⟩
  exact φ.not_zero_right _ (hx i)
end NRR.PrimeConfigurationModel
