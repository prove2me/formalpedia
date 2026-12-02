-- Prove2me | solution 1 for Formalism.L2.G.embL_val
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T22:49:33.481326+00:00
-- url     : https://prove2.me/submissions/6092e59b-b086-4b2d-8444-9dd5c6e697ee

import Definitions.hex_fb.hex_3d.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_StdSubPlacesConst
import Definitions.hex_64.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_CharZeroWittQuadratic
import Definitions.hex_55.hex_25.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_GoodRingWittExtension
import Definitions.hex_4a.hex_16.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_IsLocalRingOfComplete
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.MainNotions.G Formalism.BasicNotions.Examples₂ IsLocalRing IntermediateField
variable (p : ℕ) [hp : Fact p.Prime] (n : ℕ)
variable {p n} {LL : Type} [Field LL] [NumberField LL] (τ : LL →+* Om p n)
theorem _root_.solution (x : LL) : ((embL τ x : Lt τ) : Om p n) = τ x  := by
  rfl

