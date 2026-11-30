-- Prove2me | solution 1 for GlobalTheory.UnipotentFibration.pair_smul_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:59:45.86081+00:00
-- url     : https://prove2.me/submissions/71fb53a5-4ae8-4720-8712-f90cc99b95d9

import Mathlib
import Definitions.hex_98.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqZeroOfFibre

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.UnipotentFibration
variable {G : Type} [Group G]
variable {P N : Subgroup G} {hnorm : ∀ p ∈ P, ∀ n ∈ N, p * n * p⁻¹ ∈ N}
namespace GlobalTheory.UnipotentFibration
theorem _root_.solution (g : pairGroup P N hnorm) (z : N × G) :
    ((g • z).1 : G) = (g.1.1 : G) * z.1.1 * (g.1.2 : G)⁻¹ := rfl
end GlobalTheory.UnipotentFibration
