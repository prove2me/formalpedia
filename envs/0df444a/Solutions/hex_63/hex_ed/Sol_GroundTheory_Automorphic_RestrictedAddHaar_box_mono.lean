-- Prove2me | solution 1 for GroundTheory.Automorphic.RestrictedAddHaar.box_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:25:08.427658+00:00
-- url     : https://prove2.me/submissions/fd6435c8-335a-4bdc-8a7d-cbe3bbd523f8

import Mathlib
import Definitions.hex_b7.hex_54.Def_GroundTheory_AutomorphicForms_RestrictedHaarProduct
import Definitions.hex_8c.hex_fb.Def_GroundTheory_AutomorphicForms_RestrictedAddHaarProduct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology
open scoped ENNReal RestrictedProduct
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RestrictedAddHaar
set_option linter.unusedSectionVars false
variable {ι : Type*} {G : ι → Type*} [∀ i, AddGroup (G i)] (C : ∀ i, AddSubgroup (G i))
namespace GroundTheory.Automorphic.RestrictedAddHaar
theorem _root_.solution {T T' : Finset ι} (h : T ⊆ T') : box C T ≤ box C T' :=
  fun _ hx i hi ↦ hx i fun hiT ↦ hi (h hiT)
end GroundTheory.Automorphic.RestrictedAddHaar
