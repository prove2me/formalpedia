-- Prove2me | solution 2 for GroundTheory.Global.kerModRangeEquivOfSurjective_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:29:47.680711+00:00
-- url     : https://prove2.me/submissions/e44a215d-eb43-4f33-be6f-b3061eef2c17

import Mathlib
import Definitions.hex_8d.hex_5b.Def_GroundTheory_TateCohomology_HerbrandAbstract
import Definitions.hex_63.hex_35.Def_GroundTheory_GlobalFields_HerbrandQuotients_CycTate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open GroundTheory.GroupCoh
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
theorem solution {f g : A →+ A} (φ : f.ker →+ B)
    (hs : Function.Surjective φ) (hk : ∀ a : f.ker, φ a = 0 ↔ (a : A) ∈ g.range) (a : f.ker) :
    kerModRangeEquivOfSurjective φ hs hk (QuotientAddGroup.mk a : KerModRange f g) = φ a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
