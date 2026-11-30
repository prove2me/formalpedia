-- Prove2me | solution 1 for GlobalTheory.T.nonempty_ht_zero_addEquiv_zmod_of_sh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T01:28:47.533588+00:00
-- url     : https://prove2.me/submissions/bc93b0bf-8e1a-4a0b-8f76-99e769cc579e

import Mathlib
import Definitions.hex_a9.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologyZeroStrictlyHenselianEquiv
import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_37.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCohomologyZeroStrictlyHenselianEquivStatement
import Theorems.hex_4a.hex_67.Thm_GlobalTheory_EtC_tateTwistCohomology_zero_strictlyHenselian_equiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (q : ℕ) [NeZero q] (A : Type) [CommRing A], SH A → IsUnit (q : A) → ∀ j : ℤ, Nonempty (Ht q (sp A) 0 j ≃+ ZMod q) := by
  first | (exact @GlobalTheory.EtC.tateTwistCohomology_zero_strictlyHenselian_equiv) | (exact GlobalTheory.EtC.tateTwistCohomology_zero_strictlyHenselian_equiv) | (intros; apply GlobalTheory.EtC.tateTwistCohomology_zero_strictlyHenselian_equiv  <;> assumption)
end _root_.GlobalTheory.T
