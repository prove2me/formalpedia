-- Prove2me | solution 1 for SheetDecomposition.degree_low_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:04:56.8412+00:00
-- url     : https://prove2.me/submissions/38839942-f2b4-420b-beed-607061613944

import Definitions.hex_56.hex_be.Def_Development_WeilBound_CoreStatements_VolumeEquality_RootBranches
import Definitions.hex_d5.hex_93.Def_Development_WeilBound_CoreStatements_VolumeEquality_RootBr
import Theorems.hex_c8.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_degree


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
theorem _root_.solution {d : ℕ} (a : Fin d → ℂ) : (∑ i, C (a i) * X ^ (i : ℕ) : ℂ[X]).degree < d :=
  degree_sum_fin_lt a
end SheetDecomposition
