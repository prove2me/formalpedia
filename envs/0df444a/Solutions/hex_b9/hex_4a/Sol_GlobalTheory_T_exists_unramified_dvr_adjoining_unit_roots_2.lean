-- Prove2me | solution 2 for GlobalTheory.T.exists_unramified_dvr_adjoining_unit_roots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T22:22:45.948993+00:00
-- url     : https://prove2.me/submissions/a30bc95f-685b-499f-83f8-3e2c9d9520ef

import Mathlib
import Definitions.hex_e9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnramifiedDvrAdjoiningUnitRoots
import Mathlib
import Definitions.hex_d3.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramSub
import Definitions.hex_9b.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnramifiedExtTorsionPointsGoodReduction
import Definitions.hex_d7.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnramifiedDvrAdjoiningUnitRootsStatement
import Theorems.hex_7b.hex_9e.Thm_GlobalTheory_exists_unramSub_of_pow_eq_units


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [IsAlgClosed F] (T : Subring F) [IsDiscreteValuationRing T] (k : ℕ), IsUnit (k : T) → ∀ U : Set Tˣ, U.Finite → ∃ T' : Subring F, GlobalTheory.UnramSub T.subtype T' ∧ ∀ x : F, (∃ u ∈ U, x ^ k = ((u : T) : F)) → x ∈ T' := by
  first | exact @GlobalTheory.exists_unramSub_of_pow_eq_units | exact GlobalTheory.exists_unramSub_of_pow_eq_units | (intros; apply GlobalTheory.exists_unramSub_of_pow_eq_units <;> assumption)
end _root_.GlobalTheory.T
