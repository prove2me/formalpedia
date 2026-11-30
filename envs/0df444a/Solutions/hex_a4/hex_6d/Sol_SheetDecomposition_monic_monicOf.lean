-- Prove2me | solution 1 for SheetDecomposition.monic_monicOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:18:33.215416+00:00
-- url     : https://prove2.me/submissions/1a1c6b1c-4619-429f-a3cf-1c9fe558104a

import Definitions.hex_56.hex_be.Def_Development_WeilBound_CoreStatements_VolumeEquality_RootBranches
import Definitions.hex_d5.hex_93.Def_Development_WeilBound_CoreStatements_VolumeEquality_RootBr
import Theorems.hex_bb.hex_cf.Thm_SheetDecomposition_degree_low_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open Filter Topology Polynomial
namespace SheetDecomposition
theorem _root_.solution {d : ℕ} (a : Fin d → ℂ) : (monicOf a).Monic :=
  monic_X_pow_add (degree_low_lt a)
end SheetDecomposition
