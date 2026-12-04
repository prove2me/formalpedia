-- Prove2me | solution 1 for GlobalTheory.IdNF.line_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:18:09.452379+00:00
-- url     : https://prove2.me/submissions/e5a5febb-fcdb-45c9-9704-f8e8d6f063e8

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_65.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryHostFieldArithmeticConditionsProofStatement
import Definitions.hex_51.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedFrameSelfNormalFormExistsProof

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions
open GlobalTheory GlobalTheory.IdNF
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {n : ℕ}
namespace GlobalTheory.IdNF
theorem _root_.solution {A : Submodule (𝓞 E) E} {v : S.V} {M : Submodule (𝓞 E) S.V} (h : ∀ x ∈ A, x • v ∈ M) :
    GlobalTheory.DegCnt.line A v ≤ M := by
  rintro _ ⟨x, hx, rfl⟩; exact h x hx
end GlobalTheory.IdNF
