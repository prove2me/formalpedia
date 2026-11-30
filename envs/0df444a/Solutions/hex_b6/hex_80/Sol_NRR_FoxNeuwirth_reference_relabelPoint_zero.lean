-- Prove2me | solution 1 for NRR.FoxNeuwirth.reference_relabelPoint_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:39:35.393619+00:00
-- url     : https://prove2.me/submissions/f89d86f1-f3c3-4276-948a-a4bec4d6c10f

import Mathlib.GroupTheory.SpecificGroups.Alternating
import Definitions.hex_48.hex_49.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopCellModel
import Definitions.hex_7e.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceZero
import Theorems.hex_fc.hex_b2.Thm_NRR_FoxNeuwirth_uniformWeights_relabel
import Theorems.hex_48.hex_0c.Thm_NRR_FoxNeuwirth_reference_eq_zero_iff_weights_eq_uniform

set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : Nat}
open NRR.FoxNeuwirth
namespace NRR.FoxNeuwirth
theorem _root_.solution
    (hp : Nat.Prime p) (sigma : Equiv.Perm (Fin p)) :
    FoxNeuwirthTopCellModelPoint.reference hp
      (relabelPoint sigma (referenceZeroRepresentative hp)) = 0 := by
  rw [reference_eq_zero_iff_weights_eq_uniform]
  exact uniformWeights_relabel hp sigma
end NRR.FoxNeuwirth
