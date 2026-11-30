-- Prove2me | solution 1 for GlobalTheory.T.subsingleton_borelJacquet_of_cuspidal_segment_jacquet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:08:36.14297+00:00
-- url     : https://prove2.me/submissions/831d5887-415c-4b42-b16e-8728da5a8392

import Mathlib
import Definitions.hex_85.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonBorelJacquetOfCuspidalSegmentJacquet
import Mathlib
import Definitions.hex_e8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InstAddCommGroupTwo
import Definitions.hex_98.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubsingletonBorelJacquetOfCuspidalSegmentJacquetStatement
import Theorems.hex_0d.hex_e8.Thm_GlobalTheory_SmGL_CuspSegment_subsingleton_jacquet_unipB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SmGL.Exponents ValuativeRel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (l d : ℕ), 0 < l → 1 < d → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (W : Type) [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ (GL (Fin d) k) W) (π : Representation ℂ (GL (Fin (l * d)) k) V), IsCuspidal σ → (∀ e : (Σ _ : Fin l, Fin d) ≃ Fin (l * d), Nonempty ((jac e π).Equiv (piTensor (segTerm σ l)))) → Subsingleton (Jacquet π (unipB k (Fin (l * d)))) := by
  first | exact @GlobalTheory.SmGL.CuspSegment.subsingleton_jacquet_unipB | exact GlobalTheory.SmGL.CuspSegment.subsingleton_jacquet_unipB | (intros; apply GlobalTheory.SmGL.CuspSegment.subsingleton_jacquet_unipB <;> assumption)
end _root_.GlobalTheory.T
