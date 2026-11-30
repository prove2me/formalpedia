-- Prove2me | solution 1 for GlobalTheory.Mom.InPP.isHCParam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:37:18.177175+00:00
-- url     : https://prove2.me/submissions/16178cac-9d61-4764-bbf1-8567b18a176d

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_a8.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SubsingletonIdxZero
import Theorems.hex_4f.hex_c1.Thm_GlobalTheory_Mom_InPP_gap_ge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Mom
attribute [instance] HRep.nG HRep.iP
variable {k r : ℕ}
namespace GlobalTheory.Mom
namespace InPP
theorem _root_.solution {lam μ : Fin (2 * r + k + 1) → ℝ} {bv c h q : ℝ} (hμ : InPP lam q μ) (S : IsShape k r lam bv)
    (H : IsRange k r lam c h q) : IsHCParam μ := by
  refine ⟨fun a b hab => ?_, fun a => ?_⟩
  · have h1 := hμ.gap_ge S H hab
    have h2 : lam b < lam a := S.1.1 hab
    linarith
  · obtain ⟨m, hm⟩ := hμ.1 a
    obtain ⟨m', hm'⟩ := S.1.2 a
    exact ⟨m + m', by push_cast at *; linarith⟩
end InPP
end GlobalTheory.Mom
