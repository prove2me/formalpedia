-- Prove2me | solution 1 for GlobalTheory.T.unipotentColumnWhittakerTransform_mirabolic_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:14:27.034625+00:00
-- url     : https://prove2.me/submissions/9e96ee7d-566a-44b9-97fb-52fad863f243

import Mathlib
import Definitions.hex_84.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentColumnWhittakerTransformMirabolicInvari
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_eb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentColumnWhittakerTransformMirabolicInvariStatement
import Theorems.hex_69.hex_7d.Thm_GlobalTheory_CuspGeneric_colT_isMir_invariant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (a : ℕ) (ψ : AddChar (Ad E) ℂ), StdPsi ψ → ∀ (m : ℕ) (f : GA E a → ℂ), m + 1 < a → Good ψ (m + 1) f → ∀ γ : GL (Fin a) E, IsMir m γ → ∀ g, colT ψ (m + 1) f (ratGL E a γ * g) = colT ψ (m + 1) f g := by
  first | exact @GlobalTheory.CuspGeneric.colT_isMir_invariant | exact GlobalTheory.CuspGeneric.colT_isMir_invariant | (intros; apply GlobalTheory.CuspGeneric.colT_isMir_invariant <;> assumption)
end _root_.GlobalTheory.T
