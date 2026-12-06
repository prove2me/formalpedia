-- Prove2me | solution 2 for GlobalTheory.T.not_isOfFinOrder_heckeCharacter_value_completelySplitPrime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:58:54.465463+00:00
-- url     : https://prove2.me/submissions/8703f3ba-5e42-4065-9ffc-cf263f79724f

import Mathlib
import Definitions.hex_49.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NotIsOfFinOrderHeckeCharacterValueCompletelySpli
import Definitions.hex_b8.hex_54.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IteratedLiftChains
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_34.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NotIsOfFinOrderHeckeCharacterValueCompletelySpliStatement
import Theorems.hex_51.hex_d0.Thm_GlobalTheory_SplitValuePow_not_isOfFinOrder_val
import Theorems.hex_b4.hex_e1.Thm_GlobalTheory_SplitValue_not_isOfFinOrder_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (χ : Formalism.L2.Host.HChar D.host.E) (a : D.what₂.Tau → ℚ) (p : ℕ), χ.HasInfQ (Formalism.L2.Host.embTau D) a → (∀ τ, a τ ≠ 0) → GlobalTheory.IndefiniteRowSideFullHecke.IteratedLiftChains.SplitsCompletely D p → ∀ w : HeightOneSpectrum (𝓞 D.host.E), (p : 𝓞 D.host.E) ∈ w.asIdeal → ¬ IsOfFinOrder (χ.val w) := by
  first | exact @GlobalTheory.SplitValuePow.not_isOfFinOrder_val | exact GlobalTheory.SplitValuePow.not_isOfFinOrder_val | (intros; apply GlobalTheory.SplitValuePow.not_isOfFinOrder_val <;> assumption)
end _root_.GlobalTheory.T
