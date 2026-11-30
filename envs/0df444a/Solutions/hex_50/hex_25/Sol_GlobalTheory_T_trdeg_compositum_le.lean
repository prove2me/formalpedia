-- Prove2me | solution 1 for GlobalTheory.T.trdeg_compositum_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:21:05.021551+00:00
-- url     : https://prove2.me/submissions/5fc9f660-0fd9-4bae-bc50-503fddbeedec

import Mathlib
import Definitions.hex_15.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrdegCompositumLe
import Mathlib
import Definitions.hex_47.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrdegCompositumLeStatement
import Theorems.hex_f9.hex_aa.Thm_GlobalTheory_trdeg_le_of_closure_range_union_eq_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K₀ K₁ K₂ L : Type) [Field K₀] [Field K₁] [Field K₂] [Field L] [Algebra K₀ K₁] [Algebra K₀ K₂] [Algebra K₁ L] (φ : K₂ →+* L), φ.comp (algebraMap K₀ K₂) = (algebraMap K₁ L).comp (algebraMap K₀ K₁) → Subfield.closure (Set.range (algebraMap K₁ L) ∪ Set.range φ) = ⊤ → Algebra.trdeg K₁ L ≤ Algebra.trdeg K₀ K₂ := by
  first | exact @GlobalTheory.trdeg_le_of_closure_range_union_eq_top | exact GlobalTheory.trdeg_le_of_closure_range_union_eq_top | (intros; apply GlobalTheory.trdeg_le_of_closure_range_union_eq_top <;> assumption)
end _root_.GlobalTheory.T
