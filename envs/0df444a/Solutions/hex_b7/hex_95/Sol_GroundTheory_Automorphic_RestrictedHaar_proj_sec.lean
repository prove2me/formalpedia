-- Prove2me | solution 1 for GroundTheory.Automorphic.RestrictedHaar.proj_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:25:25.484856+00:00
-- url     : https://prove2.me/submissions/158f9b67-fbc3-4a9a-b9f8-125c7e9e6c3d

import Mathlib
import Definitions.hex_b7.hex_54.Def_GroundTheory_AutomorphicForms_RestrictedHaarProduct
import Theorems.hex_a0.hex_f2.Thm_GroundTheory_Automorphic_RestrictedHaar_proj_apply
import Theorems.hex_b2.hex_0c.Thm_GroundTheory_Automorphic_RestrictedHaar_sec_apply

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
theorem _root_.solution (T : Finset ι) (a : (i : T) → G i) : proj C T (sec C T a) = a := by
  funext i
  rw [proj_apply, sec_apply, secFun_of_mem a i.2]
end GroundTheory.Automorphic.RestrictedHaar
