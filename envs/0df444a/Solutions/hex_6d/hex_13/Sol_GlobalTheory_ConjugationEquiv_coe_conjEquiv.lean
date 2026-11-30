-- Prove2me | solution 1 for GlobalTheory.ConjugationEquiv.coe_conjEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:57:06.701651+00:00
-- url     : https://prove2.me/submissions/0e54e61d-113b-449a-998d-a2ec67227394

import Mathlib
import Definitions.hex_02.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CoeConjEquivSymm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ConjugationEquiv
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
namespace GlobalTheory.ConjugationEquiv
theorem _root_.solution (N : Subgroup G) (b : G) (hb : ∀ u : G, u ∈ N ↔ b * u * b⁻¹ ∈ N)
    (u : N) : ((conjEquiv N b hb u : N) : G) = b * (u : G) * b⁻¹ := rfl
end GlobalTheory.ConjugationEquiv
