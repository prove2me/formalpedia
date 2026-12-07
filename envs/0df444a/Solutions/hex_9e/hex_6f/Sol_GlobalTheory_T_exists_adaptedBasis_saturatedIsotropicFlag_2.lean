-- Prove2me | solution 2 for GlobalTheory.T.exists_adaptedBasis_saturatedIsotropicFlag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:24:52.995102+00:00
-- url     : https://prove2.me/submissions/100e485f-aeaa-4a8d-9376-33ada8277235

import Mathlib
import Definitions.hex_46.hex_08.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdaptedBasisSaturatedIsotropicFlag
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_38.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdaptedBasisSaturatedIsotropicFlagStatement
import Theorems.hex_e4.hex_fc.Thm_GlobalTheory_AdaptedExists_exists_isAdapted


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (I I₀ : AutInst) (e : I₀.E ≃+* I.E) (p q a : ℕ) (j : Fin a → ℕ), (∀ y, e (star y) = star (e y)) → HasSig I p q → ∑ i, j i ≤ p → ∑ i, j i ≤ q → HasSig I₀ (p - ∑ i, j i) (q - ∑ i, j i) → ∀ (xf : I.Gf) (S : Fin (a + 1) → Submodule (𝓞 I.E) (Fin I.n → I.E)), IsSatFlag I (lamX I (1, xf)) j S → ∃ Λ x₀ T T' T₀, IsAdapted I I₀ e xf j S Λ x₀ T T' T₀ := by
  first | exact @GlobalTheory.AdaptedExists.exists_isAdapted | exact GlobalTheory.AdaptedExists.exists_isAdapted | (intros; apply GlobalTheory.AdaptedExists.exists_isAdapted <;> assumption)
end _root_.GlobalTheory.T
