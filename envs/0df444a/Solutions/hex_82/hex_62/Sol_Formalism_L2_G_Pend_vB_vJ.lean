-- Prove2me | solution 1 for Formalism.L2.G.Pend.vB_vJ
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T01:50:45.761395+00:00
-- url     : https://prove2.me/submissions/5f12eff4-7e14-4b61-a6cf-6d775a0ca14d

import Definitions.hex_d1.hex_03.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetOfColSpanEq
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Formalism.L2.G.Pend Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Matrix Kronecker
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
theorem _root_.solution (j : ℕ) (v : X.Pl) : X.vB j (X.vJ j v) = v  := by
  unfold Formalism.MainNotions.FormalGroupSystem.Sys.vB Formalism.MainNotions.FormalGroupSystem.Sys.vJ
  exact Fin.ext rfl

