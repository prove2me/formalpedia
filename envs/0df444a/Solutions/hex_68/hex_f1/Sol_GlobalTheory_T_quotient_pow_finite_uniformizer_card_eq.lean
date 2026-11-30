-- Prove2me | solution 1 for GlobalTheory.T.quotient_pow_finite_uniformizer_card_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:45:14.30746+00:00
-- url     : https://prove2.me/submissions/365f14f5-7443-4204-8703-99663f90deb7

import Mathlib
import Definitions.hex_48.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotPowMaximalCharPLocalCard
import Mathlib
import Definitions.hex_72.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotPowMaximalCharPLocalCardStatement
import Theorems.hex_ff.hex_ac.Thm_GlobalTheory_quot_pow_maximal_charP_local_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : Type) [Field L] [NumberField L] (la J : Ideal (𝓞 L)) [la.IsMaximal] (l e b : ℕ), l.Prime → 0 < e → 0 < b → la ⊔ J = ⊤ → Ideal.span {((l : ℕ) : 𝓞 L)} = la ^ e * J → CharP (𝓞 L ⧸ la ^ (e * b)) (l ^ b) ∧ Finite (𝓞 L ⧸ la ^ (e * b)) ∧ ∃ π : 𝓞 L ⧸ la ^ (e * b), (∀ x : 𝓞 L ⧸ la ^ (e * b), ¬ IsUnit x ↔ π ∣ x) ∧ Ideal.span {((l : ℕ) : 𝓞 L ⧸ la ^ (e * b))} = Ideal.span {π ^ e} ∧ Nat.card (𝓞 L ⧸ la ^ (e * b)) = Nat.card ((𝓞 L ⧸ la ^ (e * b)) ⧸ Ideal.span {π}) ^ (b * e) := by
  first | exact @GlobalTheory.quot_pow_maximal_charP_local_card | exact GlobalTheory.quot_pow_maximal_charP_local_card | (intros; apply GlobalTheory.quot_pow_maximal_charP_local_card <;> assumption)
end _root_.GlobalTheory.T
