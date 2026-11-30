-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.LevelSubgroupStabilizers.IsDoubleCosetReps.pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:07:11.532953+00:00
-- url     : https://prove2.me/submissions/d853518c-0ea3-4bb4-9931-e2d5ad27540d

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_49.hex_4e.Def_Formalism_HermitianLattices_StatementMass
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_57.hex_25.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_DoubleCosetDecomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.LevelSubgroupStabilizers
open NumberField Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
namespace GlobalTheory.IndefiniteRowSideFullHecke.LevelSubgroupStabilizers
namespace IsDoubleCosetReps
theorem _root_.solution {K : Subgroup (HA (AF F) σ J)} {n : ℕ} {g : Fin n → HA (AF F) σ J}
    (h : IsDoubleCosetReps σ J K g) : 0 < n := by
  obtain ⟨i, -⟩ := h 1
  exact Fin.pos i
end IsDoubleCosetReps
end GlobalTheory.IndefiniteRowSideFullHecke.LevelSubgroupStabilizers
