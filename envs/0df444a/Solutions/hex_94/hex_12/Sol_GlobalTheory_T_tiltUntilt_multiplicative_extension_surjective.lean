-- Prove2me | solution 1 for GlobalTheory.T.tiltUntilt_multiplicative_extension_surjective
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:41:25.404947+00:00
-- url     : https://prove2.me/submissions/dee872db-85b1-41e9-a39e-6381ac19f28a

import Mathlib
import Definitions.hex_88.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltUntiltMultiplicativeExtensionSurjective
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_1b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltUntiltMultiplicativeExtensionSurjectiveStatement
import Theorems.hex_82.hex_40.Thm_GlobalTheory_PSer_TshOnto_tsh_surjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.Per GlobalTheory.PSer
open scoped Formalism.Per
set_option maxHeartbeats 1000000
theorem solution : ∀ (l : ℕ) [Fact l.Prime] (F : Type) [NormedField F] (ι : Fl l →+* F) (tsh : F →*₀ ℂ_[l]),
    (∀ z, ‖tsh z‖ = ‖z‖) → (∀ x, tsh (ι x) = sh x) → (∀ z : F, ‖z‖ ≤ 1 → ∃ x, ι x = z) →
    ∀ t : ℂ_[l], ∃ z : F, tsh z = t := by
  first | exact @GlobalTheory.PSer.TshOnto.tsh_surjective | exact GlobalTheory.PSer.TshOnto.tsh_surjective | (intros; apply GlobalTheory.PSer.TshOnto.tsh_surjective <;> assumption)
