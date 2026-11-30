-- Prove2me | solution 1 for P2M_GlobalTheory_SmGL_SmRep_ofIrr___feab9a937e76
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:25:37.57198+00:00
-- url     : https://prove2.me/submissions/65d84c64-e2ae-4642-b939-4e03ce7bb9c9

import Mathlib
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_e2.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmRep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL
open GlobalTheory GlobalTheory.SmGL
attribute [instance] SmRep.acg SmRep.mod
namespace GlobalTheory.SmGL
namespace SmRep
theorem _root_.solution {G : Type} [Group G] [TopologicalSpace G] (σ : IrrRep G) :
    (SmRep.ofIrr σ).ρ = σ.ρ := rfl
end SmRep
end GlobalTheory.SmGL
