-- Prove2me | solution 1 for GlobalTheory.addChar_norm_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:49:05.017879+00:00
-- url     : https://prove2.me/submissions/948a966b-7585-4d0d-8e59-b536835571d9

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_03.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCharacterUnitary
import Theorems.hex_a7.hex_a2.Thm_GlobalTheory_addChar_norm_eq_one_of_continuous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix Topology
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [CharZero k]
    (ψ0 : AddChar k ℂ), Continuous ψ0 → ∀ x : k, ‖ψ0 x‖ = 1 :=
  fun ψ0 hψ x => addChar_norm_eq_one_of_continuous ψ0 hψ x
end GlobalTheory
