-- Prove2me | solution 1 for GlobalTheory.T.exists_improved_approx_kummer_generator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:08:06.268688+00:00
-- url     : https://prove2.me/submissions/8d12deab-dd89-4a88-ba66-838035dc22a5

import Mathlib
import Definitions.hex_23.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsImprovedApproxKummerGenerator
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_fc.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsImprovedApproxKummerGeneratorStatement
import Theorems.hex_69.hex_11.Thm_GlobalTheory_AlmostEt_exists_approxRoot_step


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (p : ℕ), p.Prime → ∀ (F : Subfield L) (θ : ℝ≥0), θ ≤ 1 → v (p : L) ≤ 1 → (∀ u ∈ F, ∃ w ∈ F, v (u - w ^ p) ≤ θ * v u) → ∀ α y : L, α ^ p ∈ F → y ∈ F → v (α - y) ≤ v α → ∃ y' ∈ F, v (α - y') ^ p ≤ max (v (p : L) * v (α - y) * v α ^ (p - 1)) (max θ (v (p : L)) * v (α - y) ^ p) := by
  first | exact @GlobalTheory.AlmostEt.exists_approxRoot_step | exact GlobalTheory.AlmostEt.exists_approxRoot_step | (intros; apply GlobalTheory.AlmostEt.exists_approxRoot_step <;> assumption)
end _root_.GlobalTheory.T
