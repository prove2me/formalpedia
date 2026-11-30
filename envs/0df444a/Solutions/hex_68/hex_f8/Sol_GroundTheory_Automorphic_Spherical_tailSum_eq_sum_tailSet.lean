-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.tailSum_eq_sum_tailSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:28:30.845864+00:00
-- url     : https://prove2.me/submissions/01b7a66e-bb37-4270-9b32-0c3f831afeea

import Mathlib
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Definitions.hex_56.hex_72.Def_GroundTheory_AutomorphicForms_MacdonaldRecursion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical
open Finset
variable {n : ℕ}
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution (f : Fin n → ℤ) {m : ℕ} (hm : m ≤ n) :
    tailSum f hm = ∑ i ∈ tailSet hm, f i := by
  rw [tailSet, Finset.sum_map]
  rfl
end GroundTheory.Automorphic.Spherical
