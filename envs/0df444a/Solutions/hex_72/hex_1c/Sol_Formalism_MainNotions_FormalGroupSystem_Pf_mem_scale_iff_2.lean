-- Prove2me | solution 2 for Formalism.MainNotions.FormalGroupSystem.Pf.mem_scale_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:55:55.202552+00:00
-- url     : https://prove2.me/submissions/d13e25b7-d3e2-4d3b-be74-86805722e2d0

import Definitions.hex_16.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PlaceB
import Definitions.hex_cb.hex_d1.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_DescentCore
import Definitions.hex_cb.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ValuationBoundAdd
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
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] {X : Sys p} (Y : Pend X)
theorem solution {M : Type*} [AddCommGroup M] [Module X.G.Kf M] [Module X.G.O M] [IsScalarTower X.G.O X.G.Kf M]
    (c : X.G.Kf) (N : Submodule X.G.O M) (x : M) : x ∈ scale c N ↔ ∃ y ∈ N, c • y = x := by 
  exact Iff.rfl
