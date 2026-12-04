-- Prove2me | solution 1 for GlobalTheory.T.isotropic_hyperbolic_complement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:08:12.323569+00:00
-- url     : https://prove2.me/submissions/b8bf898c-d028-449c-a54b-b30bfbf76174

import Mathlib
import Definitions.hex_98.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsotropicHyperbolicComplement
import Mathlib
import Definitions.hex_52.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicSplitTorusIwasawaUnitaryGroup
import Definitions.hex_b0.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsotropicHyperbolicComplementStatement
import Theorems.hex_36.hex_ff.Thm_GlobalTheory_CompanionTheory_Dblock_CompFrame_exists_comp_frame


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
theorem _root_.solution : ∀ {n D : ℕ} (ε : Fin n → Bool) (C : Matrix (Fin n) (Fin D) ℂ), Cᴴ * C = 1 → Cᴴ * Formalism.REAL.Jm ε * C = 0 → ∃ (m : ℕ) (R : Matrix (Fin n) (Fin m) ℂ) (ε' : Fin m → Bool), Rᴴ * R = 1 ∧ Formalism.REAL.Jm ε * R = R * Formalism.REAL.Jm ε' ∧ Cᴴ * R = 0 ∧ C * Cᴴ + Formalism.REAL.Jm ε * C * Cᴴ * Formalism.REAL.Jm ε + R * Rᴴ = 1 := by
  first | exact @GlobalTheory.CompanionTheory.Dblock.CompFrame.exists_comp_frame | exact GlobalTheory.CompanionTheory.Dblock.CompFrame.exists_comp_frame | (intros; apply GlobalTheory.CompanionTheory.Dblock.CompFrame.exists_comp_frame <;> assumption)
end _root_.GlobalTheory.T
