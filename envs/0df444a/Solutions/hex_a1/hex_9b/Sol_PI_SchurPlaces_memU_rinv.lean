-- Prove2me | solution 1 for PI.SchurPlaces.memU_rinv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T16:12:46.596347+00:00
-- url     : https://prove2.me/submissions/ff6e08d0-26f4-41fc-9f67-a0f7d9a6ab6c

import Mathlib
import Definitions.hex_a9.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SchurCoreA
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_d7.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ClmEqZeroOfSpan
import Theorems.hex_87.hex_e1.Thm_PI_SchurPlaces_memU_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open Matrix Formalism.MainNotions.S
open PI PI.SchurPlaces
namespace PI.SchurPlaces
theorem _root_.solution {k : ℕ} {a : Matrix (Fin k) (Fin k) ℂ} (ha : a ∈ UJset (allPos k)) : a * aᴴ = 1 :=
  mul_eq_one_comm.1 ((memU_iff a).1 ha)
end PI.SchurPlaces
