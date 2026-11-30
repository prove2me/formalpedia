-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.topGen_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:30:12.344114+00:00
-- url     : https://prove2.me/submissions/8a75b574-60a0-4beb-b9eb-532d02a083a0

import Mathlib
import Definitions.hex_e8.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ProfDefs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools
variable (l : ℕ) (G : Type) [Group G] [TopologicalSpace G]
variable {G}
namespace UpperTheory.V.AlgebraTools
theorem _root_.solution [IsTopologicalGroup G] (s : Set G) :
    TopGen s ↔ (Subgroup.closure s).topologicalClosure = ⊤ := by
  rw [TopGen, dense_iff_closure_eq, ← Subgroup.topologicalClosure_coe, ← Subgroup.coe_top,
    SetLike.coe_set_eq]
end UpperTheory.V.AlgebraTools
