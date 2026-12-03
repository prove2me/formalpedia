-- Prove2me | solution 1 for GlobalTheory.T.finite_strictlyHenselian_tateTwist_acyclic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T01:14:42.328228+00:00
-- url     : https://prove2.me/submissions/60960b43-09bd-4c9f-98ac-ea46da9f1880

import Mathlib
import Definitions.hex_ba.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteStrictlyHenselianTateTwistAcyclic
import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_15.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteStrictlyHenselianTateTwistAcyclicStatement
import Theorems.hex_30.hex_2e.Thm_GlobalTheory_EtC_GmStep_finite_sh_acyclic_twists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial GlobalTheory.EtC GlobalTheory.EtC.GmStep
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (q : ℕ) [NeZero q] (A : Type) [CommRing A], SH A → IsUnit (q : A) → ∀ (T : Type) [CommRing T] [Algebra A T],
  Module.Finite A T → ∀ s i : ℤ, 0 < s → Subsingleton (Ht q (sp T) s i) := by
  first | (exact @GlobalTheory.EtC.GmStep.finite_sh_acyclic_twists) | (exact GlobalTheory.EtC.GmStep.finite_sh_acyclic_twists) | (intros; apply GlobalTheory.EtC.GmStep.finite_sh_acyclic_twists  <;> assumption)
end _root_.GlobalTheory.T
