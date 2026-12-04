-- Prove2me | solution 2 for GlobalTheory.IdNF.aaF_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:18:04.588677+00:00
-- url     : https://prove2.me/submissions/9360e6ec-d314-46a0-b5b6-830c166bdb21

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {n : ℕ}
omit [StarRing E]
namespace GlobalTheory.IdNF
theorem _root_.solution (𝔡 : Ideal (𝓞 E)) (a : Fin r) :
    (aaF 𝔡 a)⁻¹ = (𝔡 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) ^ ((r : ℤ) - a.val) := by
  rw [aaF, zpow_neg, inv_inv]
end GlobalTheory.IdNF
