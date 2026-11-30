-- Prove2me | solution 1 for GlobalTheory.Chamber.rtStep_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:08:54.15567+00:00
-- url     : https://prove2.me/submissions/bd1b28a1-4871-437d-8dcd-969353182bac

import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_eb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootDecomposeOrthogonal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber
open scoped InnerProductSpace ContDiff Classical
open GlobalTheory GlobalTheory.Chamber
variable {k : ℕ}
namespace GlobalTheory.Chamber
theorem _root_.solution {P : Finset (SV k)} {r : A0 k} (h : ∀ w ∈ P, ⟪r, vec w⟫_ℝ = 0) {a : A0 k} (ha : a ∈ aP P) :
    ⟪r, a⟫_ℝ = 0 := by
  have : aP P ≤ (ℝ ∙ r)ᗮ := Submodule.span_le.2 (by
    rintro _ ⟨w, hw, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (h w hw))
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (this ha)
end GlobalTheory.Chamber
