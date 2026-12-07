-- Prove2me | solution 2 for Formalism.MainNotions.FormalGroupSystem.Pf.mem_scale
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:38:50.268144+00:00
-- url     : https://prove2.me/submissions/5d40b230-8051-4f08-a3d7-bf795a9b6157

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {O Kf V : Type*} [CommRing O] [Field Kf] [Algebra O Kf] [AddCommGroup V] [Module Kf V] [Module O V]
  [IsScalarTower O Kf V]
theorem solution {c : Kf} {M : Submodule O V} {x : V} : x ∈ scale c M ↔ ∃ y ∈ M, c • y = x := by 
  exact Iff.rfl
