-- Prove2me | solution 1 for GlobalTheory.T.flag_orthonormal_adapted_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T04:56:47.749246+00:00
-- url     : https://prove2.me/submissions/c6045f2d-004c-44ce-9567-80a19c1cfaaa

import Mathlib
import Definitions.hex_49.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlagOrthonormalAdaptedBasis
import Mathlib
import Definitions.hex_52.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicSplitTorusIwasawaUnitaryGroup
import Definitions.hex_81.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlagOrthonormalAdaptedBasisStatement
import Theorems.hex_fc.hex_41.Thm_GlobalTheory_CompanionTheory_Flag_exists_flag_frame


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n a : ℕ} (W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)), W 0 = ⊥ → Monotone W → ∃ (D : ℕ) (C : Matrix (Fin n) (Fin D) ℂ) (τ : Fin D → ℕ), Cᴴ * C = 1 ∧ Monotone τ ∧ (∀ c, τ c < a) ∧ ∀ (i : Fin (a + 1)) (y : Fin n → ℂ), y ∈ W i ↔ ∃ v : Fin D → ℂ, y = C *ᵥ v ∧ ∀ c, (i : ℕ) ≤ τ c → v c = 0 := by
  first | exact @GlobalTheory.CompanionTheory.Flag.exists_flag_frame | exact GlobalTheory.CompanionTheory.Flag.exists_flag_frame | (intros; apply GlobalTheory.CompanionTheory.Flag.exists_flag_frame <;> assumption)
end _root_.GlobalTheory.T
