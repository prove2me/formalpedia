-- Prove2me | solution 1 for GlobalTheory.T.exists_level_pow_prime_fourth_power_descent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:50:39.447489+00:00
-- url     : https://prove2.me/submissions/017cc4e9-ecb4-4b06-8cbe-6c18257b921e

import Mathlib
import Definitions.hex_b9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelPowPrimeFourthPowerDescent
import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_81.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelPowPrimeFourthPowerDescentStatement
import Theorems.hex_be.hex_c4.Thm_GlobalTheory_KZ_ES_desc_pow_four


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε), ∀ (l n M : ℕ), l.Prime → 0 < M → 6 * l ∣ M → ∀ f : X.Kˣ, (∀ γ ∈ CongruenceSubgroup.Gamma M, ∃ g : X.Kˣ, X.sl (ofSL γ) (f : X.K) = f * (g : X.K) ^ (l ^ n)) → ∃ (k : ℕ) (h : X.Kˣ), Lev X (M * l ^ k) ((f : X.K) ^ 4 * (h : X.K) ^ (l ^ n)) := by
  first | exact @GlobalTheory.KZ.ES.desc_pow_four | exact GlobalTheory.KZ.ES.desc_pow_four | (intros; apply GlobalTheory.KZ.ES.desc_pow_four <;> assumption)
end _root_.GlobalTheory.T
