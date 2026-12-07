-- Prove2me | solution 2 for GroundTheory.ProfCoh.zmodRepOfTorsionEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:44:11.305558+00:00
-- url     : https://prove2.me/submissions/1e5a0d2f-0a9e-41cb-8e07-0845c8e93c30

import Mathlib
import Definitions.hex_00.hex_dc.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_ConjAction
import Definitions.hex_84.hex_22.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_Scalars
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory groupCohomology
universe u
variable {G : Type} [Group G] (l : ℕ) (A : Rep.{0} (ULift.{0} ℤ) G)
  (hA : ∀ a : A, l • a = 0)
theorem solution (a : A) : zmodRepOfTorsionEquiv l A hA a = a := by 
  rfl
