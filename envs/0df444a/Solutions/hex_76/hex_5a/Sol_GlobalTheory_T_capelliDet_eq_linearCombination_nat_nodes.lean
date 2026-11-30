-- Prove2me | solution 1 for GlobalTheory.T.capelliDet_eq_linearCombination_nat_nodes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:37:32.543983+00:00
-- url     : https://prove2.me/submissions/123906a0-f94d-451c-8cda-b7057ffe8457

import Mathlib
import Definitions.hex_6b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliDetEqLinearCombinationNatNodes
import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_0c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QdetPolyMapMonic
import Definitions.hex_6e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliDetEqLinearCombinationNatNodesStatement
import Theorems.hex_2b.hex_ae.Thm_GlobalTheory_CuspRep_cap_eq_sum_nodes


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (b : ℕ) (τ : E →+* ℂ) (u : ℂ), ∃ w : Fin (b + 1) → ℂ, cap (a := b) τ u = ∑ j : Fin (b + 1), w j • cap (a := b) τ ((j : ℕ) : ℂ) := by
  first | exact @GlobalTheory.CuspRep.cap_eq_sum_nodes | exact GlobalTheory.CuspRep.cap_eq_sum_nodes | (intros; apply GlobalTheory.CuspRep.cap_eq_sum_nodes <;> assumption)
end _root_.GlobalTheory.T
