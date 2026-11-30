-- Prove2me | solution 1 for GlobalTheory.HilbTensorRep.ext_op
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T06:02:22.042429+00:00
-- url     : https://prove2.me/submissions/949eb342-350f-4025-913b-6dfc759716d2

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_4b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HilbertSchurUnitaryIrreducibleScalar
import Definitions.hex_46.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommutantScalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.HilbTensorRep
variable {ι : Type} [Fintype ι] {H : ι → Type} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] {Hs : Type} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
  {tens : (∀ i, H i) → Hs}
omit [Fintype ι] [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
namespace GlobalTheory.HilbTensorRep
theorem _root_.solution (hd : Dense (Submodule.span ℂ (Set.range tens) : Set Hs)) {A A' : Hs →L[ℂ] Hs}
    (h : ∀ x, A (tens x) = A' (tens x)) : A = A' := ContinuousLinearMap.ext_on hd (by rintro _ ⟨x, rfl⟩; exact h x)
end GlobalTheory.HilbTensorRep
