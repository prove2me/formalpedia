-- Prove2me | solution 1 for UpperTheory.Esk.ExponentialSlopeDerivatives.fin_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:38:07.56816+00:00
-- url     : https://prove2.me/submissions/0b609510-1783-45a5-8dcd-fc7c74b9a8c4

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_45.hex_27.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfMult
import Theorems.hex_aa.hex_96.Thm_UpperTheory_Esk_ExponentialSlopeDerivatives_A_conj
import Theorems.hex_6c.hex_1e.Thm_UpperTheory_Esk_ExponentialSlopeDerivatives_conj_inj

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
theorem _root_.solution (hB : B1b) (δ : ℝ) (g : PG F) (y : D.Y) :
    ((A D δ (g • y)).Finite ↔ (A D δ y).Finite) ∧ (A D δ (g • y)).ncard = (A D δ y).ncard := by
  rw [A_conj D hB δ g y]
  exact ⟨Set.finite_image_iff (conj_inj g).injOn, Set.ncard_image_of_injective _ (conj_inj g)⟩
end UpperTheory.Esk.ExponentialSlopeDerivatives
