-- Prove2me | solution 1 for UpperTheory.Esk.ExponentialSlopeDerivatives.mem_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:37:55.555392+00:00
-- url     : https://prove2.me/submissions/b6bfc748-d97b-48f9-9784-75c154acfaef

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_45.hex_27.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfMult
import Theorems.hex_58.hex_13.Thm_UpperTheory_Esk_ExponentialSlopeDerivatives_near_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ExponentialSlopeDerivatives
variable {F I Gf : Type} [Field F] [Group Gf] (D : Dat F I Gf)
namespace UpperTheory.Esk.ExponentialSlopeDerivatives
theorem _root_.solution (hB : B1b) (δ : ℝ) (g γ : PG F) (y : D.Y) :
    g * γ * g⁻¹ ∈ A D δ (g • y) ↔ γ ∈ A D δ y := by
  simp only [A, Set.mem_setOf_eq, Prod.smul_fst, Prod.smul_snd, mul_smul, inv_smul_smul,
    smul_left_cancel_iff, near_smul D hB]
end UpperTheory.Esk.ExponentialSlopeDerivatives
