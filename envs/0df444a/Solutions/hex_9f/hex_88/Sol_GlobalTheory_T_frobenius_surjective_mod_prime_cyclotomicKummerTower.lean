-- Prove2me | solution 1 for GlobalTheory.T.frobenius_surjective_mod_prime_cyclotomicKummerTower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:20:21.41091+00:00
-- url     : https://prove2.me/submissions/a5611c26-3516-426c-a5a2-1177c2b873f0

import Mathlib
import Definitions.hex_33.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrobeniusSurjectiveModPrimeCyclotomicKummerTower
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_6c.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrobeniusSurjectiveModPrimeCyclotomicKummerTowerStatement
import Theorems.hex_c9.hex_86.Thm_GlobalTheory_K5_frob_surj_adjoin_tower


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω] (T : Tower p Ω), ∀ x ∈ Algebra.adjoin (O0 p) (Set.range T.ζ ∪ Set.range T.qq), ∃ y ∈ Algebra.adjoin (O0 p) (Set.range T.ζ ∪ Set.range T.qq), ∃ z ∈ Algebra.adjoin (O0 p) (Set.range T.ζ ∪ Set.range T.qq), x = y ^ p + (p : Ω) * z := by
  first | exact @GlobalTheory.K5.frob_surj_adjoin_tower | exact GlobalTheory.K5.frob_surj_adjoin_tower | (intros; apply GlobalTheory.K5.frob_surj_adjoin_tower <;> assumption)
end _root_.GlobalTheory.T
