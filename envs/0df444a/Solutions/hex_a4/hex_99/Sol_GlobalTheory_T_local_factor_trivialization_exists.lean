-- Prove2me | solution 1 for GlobalTheory.T.local_factor_trivialization_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:45:18.676577+00:00
-- url     : https://prove2.me/submissions/b6ed96e5-28dd-4922-8cf7-0cb84c4eee83

import Mathlib
import Definitions.hex_8c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorTrivializationExists
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_88.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorTrivializationExistsStatement
import Theorems.hex_6c.hex_6f.Thm_GlobalTheory_ThetaTranslateLocal_exists_local_theta_translate_iso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ∀ (j : Fl g → Pt E g → ℂ), IsFactor B τ (stdLat g) j → (∃ ι, IsBundleIso B τ (stdLat g) (mulPullFactor (-1) j) j ι) → InducesPolarisation B τ (stdLat g) j → ∀ b₀ ∈ B, ∃ U : Set E, IsOpen U ∧ b₀ ∈ U ∧ U ⊆ B ∧ ∃ (x : Fl g) (φ : Pt E g → ℂ), IsBundleIso U τ (stdLat g) (translPullFactor τ x (fun l P => Complex.exp (2 * π * Complex.I * thetaExp (τ P.1) l P.2))) j φ := by
  first | exact @GlobalTheory.ThetaTranslateLocal.exists_local_theta_translate_iso | exact GlobalTheory.ThetaTranslateLocal.exists_local_theta_translate_iso | (intros; apply GlobalTheory.ThetaTranslateLocal.exists_local_theta_translate_iso <;> assumption)
end _root_.GlobalTheory.T
