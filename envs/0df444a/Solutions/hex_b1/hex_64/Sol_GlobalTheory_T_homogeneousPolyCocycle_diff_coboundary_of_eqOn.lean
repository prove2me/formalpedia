-- Prove2me | solution 1 for GlobalTheory.T.homogeneousPolyCocycle_diff_coboundary_of_eqOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:14:08.397293+00:00
-- url     : https://prove2.me/submissions/7cb2aca8-9eb0-4fe2-87d0-fe7842c3cd8b

import Mathlib
import Definitions.hex_46.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HomogeneousPolyCocycleDiffCoboundaryOfEqOn
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_ba.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HomogeneousPolyCocycleDiffCoboundaryOfEqOnStatement
import Theorems.hex_09.hex_00.Thm_GlobalTheory_KZ_H3_adj_of_near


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
theorem _root_.solution : ∀ (N l w n : ℕ), 0 < N → l.Prime → l ≠ 2 → ¬ l ∣ N → Odd w → ∀ z z' : SL(2, ℤ) → MvPolynomial (Fin 2) (ZMod (l ^ n)), IsCoc w (Gam N l) z → IsCoc w (Gam N l) z' → Near z z' → ∃ p : MvPolynomial (Fin 2) (ZMod (l ^ n)), p.IsHomogeneous w ∧ ∀ γ ∈ Gam N l, z γ - z' γ = slP (γ : Matrix (Fin 2) (Fin 2) ℤ) p - p := by
  first | exact @GlobalTheory.KZ.H3.adj_of_near | exact GlobalTheory.KZ.H3.adj_of_near | (intros; apply GlobalTheory.KZ.H3.adj_of_near <;> assumption)
end _root_.GlobalTheory.T
