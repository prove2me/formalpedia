-- Prove2me | solution 1 for GroundTheory.Automorphic.RestrictedHaar.mem_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:17:46.554237+00:00
-- url     : https://prove2.me/submissions/4ca8eefa-88f3-475b-b255-b42dd19346b8

import Mathlib
import Definitions.hex_b7.hex_54.Def_GroundTheory_AutomorphicForms_RestrictedHaarProduct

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
open GroundTheory.Automorphic.RestrictedHaar
set_option linter.unusedSectionVars false
variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] (C : ∀ i, Subgroup (G i))
namespace GroundTheory.Automorphic.RestrictedHaar
theorem _root_.solution {T : Finset ι} {x : Πʳ i, [G i, (C i : Set (G i))]} :
    x ∈ box C T ↔ ∀ i, i ∉ T → x i ∈ C i := Iff.rfl
end GroundTheory.Automorphic.RestrictedHaar
