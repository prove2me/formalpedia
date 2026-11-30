-- Prove2me | solution 1 for GlobalTheory.T.frameStabiliser_mapsTo_completedLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:18:53.297198+00:00
-- url     : https://prove2.me/submissions/bf8d2cae-2de8-47c6-9529-505452e2afc5

import Mathlib
import Definitions.hex_c1.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameStabiliserMapsToCompletedLattice
import Mathlib
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_e1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameStabiliserMapsToCompletedLatticeStatement
import Theorems.hex_c0.hex_43.Thm_GlobalTheory_stab_hatL_mapsTo


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ} (β : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) (Λ : Submodule (𝓞 E) (Fin n → E)), Formalism.L2.DIV.IsFrame β Λ → ∀ x ∈ Formalism.L2.DIV.St β, ∀ v ∈ Formalism.L2.Herm.hatL (F := F) Λ, x.1 *ᵥ v ∈ Formalism.L2.Herm.hatL (F := F) Λ := by
  first | exact @GlobalTheory.stab_hatL_mapsTo | exact GlobalTheory.stab_hatL_mapsTo | (intros; apply GlobalTheory.stab_hatL_mapsTo <;> assumption)
end _root_.GlobalTheory.T
