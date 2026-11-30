-- Prove2me | solution 1 for GroundTheory.Automorphic.RestrictedAddHaar.continuous_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:37:17.555184+00:00
-- url     : https://prove2.me/submissions/2274ceac-59d2-4858-a00e-06ebb45d6ae7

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
variable [∀ i, TopologicalSpace (G i)]
namespace GroundTheory.Automorphic.RestrictedAddHaar
theorem _root_.solution (T : Finset ι) : Continuous (proj C T) :=
  continuous_pi fun i ↦ RestrictedProduct.continuous_eval (i : ι)
end GroundTheory.Automorphic.RestrictedAddHaar
