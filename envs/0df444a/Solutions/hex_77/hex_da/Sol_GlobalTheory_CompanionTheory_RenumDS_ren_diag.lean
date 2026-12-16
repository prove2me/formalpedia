-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RenumDS.ren_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:24:09.342264+00:00
-- url     : https://prove2.me/submissions/b9b2f815-8450-4220-98ed-229b2b957a15

import Mathlib
import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_cd.hex_82.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_KTypesAbove
import Definitions.hex_8c.hex_26.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_GlobalTheory_ExistsExpUnitary
import Definitions.hex_95.hex_3e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ContinuousUnitsRenSymm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset PI.UpqRep
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RenumDS
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RenumDS
theorem _root_.solution (r : Equiv.Perm (Fin n)) (d : Fin n → ℂ) : ren r (diagonal d) = diagonal (d ∘ r) :=
  Matrix.submatrix_diagonal_equiv d r
end GlobalTheory.CompanionTheory.RenumDS
