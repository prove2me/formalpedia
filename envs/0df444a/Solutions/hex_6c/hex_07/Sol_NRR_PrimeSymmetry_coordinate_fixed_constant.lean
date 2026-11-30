-- Prove2me | solution 1 for NRR.PrimeSymmetry.coordinate_fixed_constant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:16:27.770172+00:00
-- url     : https://prove2.me/submissions/c954d349-dc7c-41e8-8197-d12a87a2d983

import Definitions.hex_3c.hex_e5.Def_NRR_PrimeModel_Actions
import Definitions.hex_9a.hex_a4.Def_NRR_PrimeModel_FixedVectors
import Theorems.hex_38.hex_b6.Thm_NRR_PrimeSymmetry_exists_map_label


set_option autoImplicit true
open NRR
variable {p : ℕ}
namespace NRR
namespace PrimeSymmetry
theorem _root_.solution
    (hp : Nat.Prime p) (v : Fin p → ℝ)
    (hfix : ∀ g : PrimeSymmetry hp, g • v = v) :
    ∀ i j, v i = v j := by
  intro i j
  obtain ⟨g, hg⟩ := PrimeSymmetry.exists_map_label hp j i
  have h := congrFun (hfix g) i
  have hsymm : (PrimeSymmetry.toPerm hp g).symm i = j := by
    exact (PrimeSymmetry.toPerm hp g).symm_apply_eq.mpr hg.symm
  rw [PrimeSymmetry.smul_coordinate_apply, hsymm] at h
  exact h.symm
end PrimeSymmetry
end NRR
