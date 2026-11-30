-- Prove2me | solution 1 for GlobalTheory.T.exists_padic_cocycle_of_compatible_poly_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:22:20.682422+00:00
-- url     : https://prove2.me/submissions/0cb66703-54a0-459d-af93-aec20ea69484

import Mathlib
import Definitions.hex_b8.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPadicCocycleOfCompatiblePolyFamily
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_8a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPadicCocycleOfCompatiblePolyFamilyStatement
import Theorems.hex_06.hex_15.Thm_GlobalTheory_KZ_H3_cocycle_lift_of_fam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (N l w : ℕ) [Fact l.Prime], 0 < N → l ≠ 2 → ¬ l ∣ N → Odd w → ∀ Φ, IsFam l w (Gam N l) Φ → ∃ z : SL(2, ℤ) → MvPolynomial (Fin 2) ℤ_[l], IsCoc w (Gam N l) z ∧ ∀ n, Near (fun δ => MvPolynomial.map (PadicInt.toZModPow n) (z δ)) (Φ n) := by
  first | exact @GlobalTheory.KZ.H3.cocycle_lift_of_fam | exact GlobalTheory.KZ.H3.cocycle_lift_of_fam | (intros; apply GlobalTheory.KZ.H3.cocycle_lift_of_fam <;> assumption)
end _root_.GlobalTheory.T
